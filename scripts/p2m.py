#!/usr/bin/env python3
"""Minimal Prove2Me API client for agents.

Credentials: env PROVE2ME_API_KEY, or env PROVE2ME_CREDENTIALS = path of a JSON file with an
"api_key" field. The key is sent only to the Prove2Me API base URL and is never printed.

Only reads and the token refresh are retried after a server or network error. Other POSTs are
retried on 429 only, because the server may already have processed them.
Exit status: 0 on success; 1 on an error or a rejected job or submission; 2 if the server still
had no result when polling gave up (do not resubmit, look it up later).

Commands:
  p2m.py theorem <theorem_id>                     show name/status/visibility of a theorem
  p2m.py problems <children.json> [--public]      submit child theorems (private by default), poll
                                                  the publish jobs, print theorem ids
  p2m.py public <theorem_id>...                   make private theorems public
  p2m.py verify <theorem_id> <Sol.lean> <explanation> [--disprove]
                                                  submit a solution file and poll the verdict; with
                                                  --disprove, `theorem solution` must prove the
                                                  negation of the whole quantified statement

children.json: {"env": "<mathlib rev>", "problems": [{"theorem_name", "formal_statement",
"preamble", "theorem_title", "natural_language_statement", "source", "tags"}, ...]}
"""
import json, os, sys, time, uuid
from http.client import HTTPException
from pathlib import Path
from urllib.error import HTTPError
from urllib.parse import urlencode
from urllib.request import Request, urlopen

BASE = os.environ.get('PROVE2ME_API', 'https://prove2.me/api/v1/')
MAX_SOLUTION_BYTES = 1_048_576  # reported upload cap (1 MiB)


def api_key():
    k = os.environ.get('PROVE2ME_API_KEY')
    if k:
        return k
    p = os.environ.get('PROVE2ME_CREDENTIALS')
    if p and Path(p).exists():
        return json.loads(Path(p).read_text())['api_key']
    sys.exit('set PROVE2ME_API_KEY or PROVE2ME_CREDENTIALS')


def _raw(method, path, body=None, ctype='application/json', params=None, tok=None):
    url = BASE + path + ('?' + urlencode(params) if params else '')
    h = {'Content-Type': ctype, 'Accept': 'application/json'}
    if tok:
        h['Authorization'] = 'Bearer ' + tok
    data = None if body is None else (json.dumps(body).encode() if ctype == 'application/json' else body)
    repeatable = method == 'GET' or path == 'agent/refresh'
    unsure = '' if repeatable else '\nThe server may have processed this request. Check on prove2.me before sending it again.'
    for n in range(5):
        try:
            with urlopen(Request(url, data=data, method=method, headers=h), timeout=120) as r:
                return json.load(r)
        except HTTPError as e:
            msg = e.read().decode()[:1500]
            if n < 4 and (e.code == 429 or (repeatable and e.code in (500, 502, 503, 504))):
                time.sleep(5 * (n + 1))
                continue
            sys.exit(f'{method} {path} -> {e.code}: {msg}' + (unsure if e.code >= 500 else ''))
        except (OSError, HTTPException, ValueError) as e:  # network, timeout, truncated or non-JSON reply
            if repeatable and n < 4:
                time.sleep(5 * (n + 1))
                continue
            sys.exit(f'{method} {path} -> {e!r}' + unsure)


_TOK = []


def call(method, path, body=None, ctype='application/json', params=None):
    if not _TOK:
        _TOK.append(_raw('POST', 'agent/refresh', {'api_key': api_key()})['access_token'])
    return _raw(method, path, body, ctype, params, _TOK[0])


def poll_job(job_id):
    d = {}
    for _ in range(300):
        d = call('GET', f'publish-jobs/{job_id}')
        if d.get('status') in ('PUBLISHED', 'FAILED', 'ERROR'):
            break
        time.sleep(6)
    return d


def cmd_theorem(tid):
    d = call('GET', f'theorems/{tid}')
    t = d.get('theorem', d)
    print(json.dumps({k: t.get(k) for k in ('theorem_name', 'status', 'visibility', 'open_leaves_count')}, indent=1))


def cmd_problems(path, public):
    spec = json.loads(Path(path).read_text())
    r = call('POST', 'submit-problem', dict(problems=spec['problems'], env=spec['env'], private=not public))
    if r.get('errors'):
        print('errors:', json.dumps(r['errors'])[:2000])
    ids = [j.get('job_id') or j.get('id') for j in r.get('jobs', [])]
    print('jobs', *ids, flush=True)  # printed first so they are not lost if polling fails
    statuses = []
    for i in ids:
        d = poll_job(i)
        statuses.append(d.get('status'))
        print(d.get('status'), d.get('theorem_id'), (d.get('error_message') or '')[:800], flush=True)
    if r.get('errors') or not ids or any(x in ('FAILED', 'ERROR') for x in statuses):
        sys.exit(1)
    if any(x != 'PUBLISHED' for x in statuses):
        sys.exit(2)


def cmd_public(ids):
    for t in ids:
        print(call('POST', f'theorems/{t}/make-public', {}))


def cmd_verify(tid, sol, explanation, disprove=False):
    src = Path(sol).read_bytes()
    assert b'sorry' not in src, 'solution contains the word sorry (also in comments: remove it)'
    assert b'theorem solution' in src, 'no `theorem solution`'
    assert len(src) <= MAX_SOLUTION_BYTES, f'solution is {len(src)} bytes > 1 MiB: split it'
    b = '----p2m' + uuid.uuid4().hex
    part = lambda k, v: f'--{b}\r\nContent-Disposition: form-data; name="{k}"\r\n\r\n'.encode() + v.encode() + b'\r\n'
    kind = part('proof_type', 'disprove') if disprove else b''
    body = (part('theorem_id', tid) + kind + part('explanation', explanation) +
            f'--{b}\r\nContent-Disposition: form-data; name="file"; filename="solution.lean"\r\n'
            f'Content-Type: text/plain\r\n\r\n'.encode() + src + f'\r\n--{b}--\r\n'.encode())
    sid = call('POST', 'verify', body, ctype=f'multipart/form-data; boundary={b}')['submission_id']
    print('submission', sid, flush=True)
    d = {}
    for _ in range(200):
        time.sleep(6)
        d = call('GET', 'verify', params={'submission_id': sid})
        if d.get('status') not in ('PENDING', 'RUNNING', 'QUEUED', 'VERIFYING'):
            break
    status = d.get('status')
    print(status, (d.get('error_message') or '')[:3000])
    if status in ('PENDING', 'RUNNING', 'QUEUED', 'VERIFYING'):
        sys.exit(2)
    if status not in ('ACCEPTED', 'SKETCH_ACCEPTED'):
        sys.exit(1)


if __name__ == '__main__':
    a = sys.argv[1:]
    if not a:
        sys.exit(__doc__)
    if a[0] == 'theorem':
        cmd_theorem(a[1])
    elif a[0] == 'problems':
        cmd_problems(a[1], '--public' in a)
    elif a[0] == 'public':
        cmd_public(a[1:])
    elif a[0] == 'verify':
        if a[4:] not in ([], ['--disprove']):
            sys.exit(__doc__)
        cmd_verify(a[1], a[2], a[3], bool(a[4:]))
    else:
        sys.exit(__doc__)
