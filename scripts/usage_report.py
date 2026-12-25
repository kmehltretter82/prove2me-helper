#!/usr/bin/env python3
"""Token usage per Claude Code session and per subagent, read from the local transcripts.

usage: usage_report.py [SESSION_ID] [--project DIR]
  DIR defaults to the most recently used project under ~/.claude/projects; SESSION_ID to its newest session.
Prints one row per transcript: model(s), API requests, output, cache read, cache write, the first
line of the task, and totals by model. Read-only. Token counts, no prices."""
import json, sys, glob, os
from collections import defaultdict
root = os.path.expanduser('~/.claude/projects')
proj = max(glob.glob(root + '/*/'), key=os.path.getmtime).rstrip('/')
args = [a for a in sys.argv[1:]]
if '--project' in args:
    i = args.index('--project'); proj = args[i + 1]; del args[i:i + 2]
sess = args[0] if args else max(glob.glob(proj + '/*.jsonl'), key=os.path.getmtime).rsplit('/', 1)[1][:-6]

def scan(path):
    seen, per = set(), defaultdict(lambda: [0, 0, 0, 0, 0])
    task = ''
    for l in open(path):
        try: d = json.loads(l)
        except Exception: continue
        m = d.get('message')
        if not isinstance(m, dict): continue
        if not task and d.get('type') == 'user':
            c = m.get('content')
            t = c if isinstance(c, str) else next((x.get('text', '') for x in c if isinstance(x, dict) and x.get('type') == 'text'), '') if isinstance(c, list) else ''
            task = ' '.join(t.split())[:70]
        u = m.get('usage'); mid = m.get('id')
        if not u or mid in seen: continue
        seen.add(mid)
        r = per[m.get('model', '?')]
        r[0] += 1; r[1] += u.get('output_tokens', 0); r[2] += u.get('cache_read_input_tokens', 0)
        r[3] += u.get('cache_creation_input_tokens', 0); r[4] += u.get('input_tokens', 0)
    return per, task

rows, tot = [], defaultdict(lambda: [0, 0, 0, 0, 0])
files = [('main', f'{proj}/{sess}.jsonl')] + [(os.path.basename(f)[6:-6], f) for f in sorted(glob.glob(f'{proj}/{sess}/subagents/*.jsonl'), key=os.path.getmtime)]
for name, f in files:
    if not os.path.exists(f): continue
    per, task = scan(f)
    for mdl, r in per.items():
        rows.append((name, mdl, r, task if name != 'main' else '(main session)'))
        for k in range(5): tot[mdl][k] += r[k]
fmt = lambda n: f'{n/1e6:.2f}M' if n >= 1e6 else f'{n/1e3:.0f}k'
print(f'session {sess}')
print(f"{'agent':<18}{'model':<18}{'req':>5}{'out':>8}{'cacheR':>9}{'cacheW':>8}  task")
for name, mdl, r, task in rows:
    print(f'{name[:17]:<18}{mdl[:17]:<18}{r[0]:>5}{fmt(r[1]):>8}{fmt(r[2]):>9}{fmt(r[3]):>8}  {task}')
print('\nTOTAL by model:')
for mdl, r in tot.items():
    print(f'  {mdl:<18} req {r[0]:>5}  out {fmt(r[1]):>7}  cacheR {fmt(r[2]):>8}  cacheW {fmt(r[3]):>7}')
