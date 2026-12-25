"""|W| = 1 leftovers: add one chord (between S-nodes, old or new) and test again."""
from collections import Counter
from itertools import combinations
from bm import *
import graft44 as g
from classify import K33s, K5s, three_connected, matrix_of


def extensions(x):
    WE, nb, grp, branch, lines = x
    old = list(branch.values()) + [v for s in lines.values() for v in s]
    old += [('b', v) for v in range(6) if v not in branch]
    new = [('n', 0), ('n', 1)]
    for a, b in combinations(old + new, 2):
        labs = [p for p in (a, b) if p[0] == 'b' or p[0] == 'n']
        br = dict(branch)
        for p in (a, b):
            if p[0] == 'b':
                br[p[1]] = p
        todo = [p for p in (a, b) if p[0] == 'n']

        def place(i, lns):
            if i == len(todo):
                yield lns
                return
            for e in g.LINES:
                cur = lns.get(e, ())
                for k in range(len(cur) + 1):
                    nl = dict(lns)
                    nl[e] = cur[:k] + (todo[i],) + cur[k:]
                    yield from place(i + 1, nl)
        for lns in place(0, dict(lines)):
            yield a, b, br, lns


def cols_of(x, a, b, br, lns):
    WE, nb, grp = x[0], x[1], x[2]
    W = [('w', 0)]
    extra = [(W[0], ('t', t)) for t in nb[0]] + [(W[0], ('y', 0)), (a, b)]
    name, edges = g.build(br, lns, extra, W)
    T = [name[('t', i)] for i in range(3)] + [name[W[0]]]
    return [(1 << u) | (1 << v) for u, v in edges if u != v] + [sum(1 << t for t in T)]


if __name__ == "__main__":
    nones = g.run(1)
    total, bad = Counter(), []
    for i, x in enumerate(nones):
        seen, c = set(), Counter()
        for a, b, br, lns in extensions(x):
            cols = cols_of(x, a, b, br, lns)
            if len(set(cols)) < len(cols):
                continue  # parallel edge
            key = frozenset(cols)
            if key in seen:
                continue
            seen.add(key)
            got = minors_in(cols, [F7s]) or minors_in(cols, [F7]) or minors_in(cols, [R10, R12])
            if got:
                c[",".join(got)] += 1
            elif minors_in(cols, [K33s]) or minors_in(cols, [K5s]):
                c["NOT GRAPHIC, none of four"] += 1
                bad.append((i, a, b, br, lns))
            else:
                c["graphic"] += 1
        print(i, dict(c), flush=True)
        total += c
    print("total", dict(total))
    for x in bad[:20]:
        print(x)
