"""Plan section 4.4: grafts (S + W, T), S a subdivision of K33, |T| = 4.

W nodes are cubic, lie in T, have exactly two neighbours in T and one outside T.
Every S-node used is a branch node or an interior node of one of the 9 lines.
"""
import sys
from itertools import combinations, permutations, product
from collections import Counter
from bm import *

BR = range(6)
LINES = [(a, b) for a in (0, 1, 2) for b in (3, 4, 5)]
AUT = []
for p in permutations((0, 1, 2)):
    for q in permutations((3, 4, 5)):
        AUT.append({0: p[0], 1: p[1], 2: p[2], 3: q[0], 4: q[1], 5: q[2]})
        AUT.append({0: q[0], 1: q[1], 2: q[2], 3: p[0], 4: p[1], 5: p[2]})


def placements(labels):
    """All ways to put distinct S-nodes `labels` on the subdivision: {pos}, ordered lines."""
    def go(i, branch, lines):
        if i == len(labels):
            yield dict(branch), {k: tuple(v) for k, v in lines.items()}
            return
        x = labels[i]
        for v in BR:
            if v not in branch:
                branch[v] = x
                yield from go(i + 1, branch, lines)
                del branch[v]
        for e in LINES:
            cur = lines.get(e, [])
            for k in range(len(cur) + 1):
                lines[e] = cur[:k] + [x] + cur[k:]
                yield from go(i + 1, branch, lines)
            if cur:
                lines[e] = cur
            else:
                del lines[e]
    yield from go(0, {}, {})


def canon(branch, lines, relabs):
    """Canonical key up to Aut(K33) and the allowed relabellings of the S-labels."""
    best = None
    for s in AUT:
        for rl in relabs:
            b = tuple(sorted((s[v], rl[x]) for v, x in branch.items()))
            ls = []
            for (u, v), seq in lines.items():
                u2, v2 = s[u], s[v]
                seq2 = [rl[x] for x in seq]
                if u2 > v2:
                    u2, v2, seq2 = v2, u2, seq2[::-1]
                ls.append(((u2, v2), tuple(seq2)))
            key = (b, tuple(sorted(ls)))
            if best is None or key < best:
                best = key
    return best


def build(branch, lines, extra_edges, extra_nodes):
    name = {}
    for v in BR:
        name[branch.get(v, ('k', v))] = v
    n = 6
    for seq in lines.values():
        for x in seq:
            name[x] = n
            n += 1
    for x in extra_nodes:
        name[x] = n
        n += 1
    edges = []
    for (u, v) in LINES:
        path = [u] + [name[x] for x in lines.get((u, v), ())] + [v]
        edges += list(zip(path, path[1:]))
    edges += [(name[a], name[b]) for a, b in extra_edges]
    return name, edges


def all_on_one_line(branch, lines, pts):
    at = {x: v for v, x in branch.items()}
    for (u, v) in LINES:
        on = set(lines.get((u, v), ()))
        if all(x in on or at.get(x) in (u, v) for x in pts):
            return True
    return False


def set_partitions(xs):
    if not xs:
        yield []
        return
    first, rest = xs[0], xs[1:]
    for p in set_partitions(rest):
        yield [[first]] + p
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]


def configs(k):
    """(name, W-graph, T_S neighbours per w, |T_S|, non-T groups)."""
    W = list(range(k))
    pairs = list(combinations(W, 2))
    ts = 4 - k
    seen = set()
    for m in range(1 << len(pairs)):
        WE = [pairs[i] for i in range(len(pairs)) if m >> i & 1]
        deg = [sum(w in e for e in WE) for w in W]
        if any(d > 2 or 2 - d > ts for d in deg):
            continue
        for nb in product(*[list(combinations(range(ts), 2 - deg[w])) for w in W]):
            for grp in set_partitions(W):
                keys = []
                for pw in permutations(W):
                    for pt in permutations(range(ts)):
                        keys.append((
                            tuple(sorted(tuple(sorted((pw[a], pw[b]))) for a, b in WE)),
                            tuple(x for _, x in sorted((pw[w], tuple(sorted(pt[t] for t in nb[w]))) for w in W)),
                            tuple(sorted(tuple(sorted(pw[w] for w in g)) for g in grp))))
                key = min(keys)
                if key not in seen:
                    seen.add(key)
                    yield WE, nb, ts, grp


def run(k, only_off_line=True):
    total = Counter()
    nones = []
    for WE, nb, ts, grp in configs(k):
        T_S = [('t', i) for i in range(ts)]
        Y = [('y', i) for i in range(len(grp))]
        W = [('w', i) for i in range(k)]
        yof = {w: i for i, g in enumerate(grp) for w in g}
        extra = [(W[a], W[b]) for a, b in WE]
        extra += [(W[w], T_S[t]) for w in range(k) for t in nb[w]]
        extra += [(W[w], Y[yof[w]]) for w in range(k)]
        # relabellings preserving the incidence with W (after permuting W)
        def sig(pw, pt, py):
            e = set()
            for a, b in extra:
                f = lambda x: ('w', pw[x[1]]) if x[0] == 'w' else ('t', pt[x[1]]) if x[0] == 't' else ('y', py[x[1]])
                e.add(frozenset((f(a), f(b))))
            return frozenset(e)
        base = sig(list(range(k)), list(range(ts)), list(range(len(grp))))
        relabs = []
        for pw in permutations(range(k)):
            for pt in permutations(range(ts)):
                for py in permutations(range(len(grp))):
                    if sig(pw, pt, py) == base:
                        rl = {('t', i): ('t', pt[i]) for i in range(ts)}
                        rl.update({('y', i): ('y', py[i]) for i in range(len(grp))})
                        if rl not in relabs:
                            relabs.append(rl)
        seen = set()
        cnt = Counter()
        for branch, lines in placements(T_S + Y):
            key = canon(branch, lines, relabs)
            if key in seen:
                continue
            seen.add(key)
            if only_off_line and all_on_one_line(branch, lines, T_S + Y):
                continue
            name, edges = build(branch, lines, extra, W)
            T = [name[x] for x in T_S + W]
            assert len(set(T)) == 4
            cols = [(1 << a) | (1 << b) for a, b in edges] + [sum(1 << t for t in T)]
            got = minors_in(cols, [F7s]) or minors_in(cols, [F7]) or minors_in(cols, [R10, R12])
            tag = ",".join(sorted(got)) or "none"
            cnt[tag] += 1
            if not got:
                nones.append((WE, nb, grp, branch, lines))
        print(f"  W-edges {WE} T_S-nbrs {nb} y-groups {grp}: {dict(cnt)}", flush=True)
        total += cnt
    print(f"|W|={k} total {sum(total.values())}: {dict(total)}")
    return nones


if __name__ == "__main__":
    for k in map(int, sys.argv[1:]):
        for x in run(k):
            print("   none:", x)
