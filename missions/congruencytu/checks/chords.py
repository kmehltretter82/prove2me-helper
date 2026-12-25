"""|W| = 1 leftovers: add one chord (between S-nodes, old or new) and test again."""
from collections import Counter
from itertools import combinations
from bm import *
import graft44 as g
from classify import matrix_of, three_connected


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


def cols_of(x, a, b, br, lns, k):
    WE, nb, grp = x[0], x[1], x[2]
    W = [('w', i) for i in range(k)]
    yof = {w: i for i, gr in enumerate(grp) for w in gr}
    extra = [(W[p], W[q]) for p, q in WE] + [(W[w], ('t', t)) for w in range(k) for t in nb[w]]
    extra += [(W[w], ('y', yof[w])) for w in range(k)] + [(a, b)]
    name, edges = g.build(br, lns, extra, W)
    T = [name[('t', i)] for i in range(4 - k)] + [name[w] for w in W]
    return [(1 << u) | (1 << v) for u, v in edges if u != v] + [sum(1 << t for t in T)]


if __name__ == "__main__":
    import sys
    nones = g.run(int(sys.argv[1]))
    total, bad = Counter(), []
    for i, x in enumerate(nones):
        seen, c = set(), Counter()
        for a, b, br, lns in extensions(x):
            cols = cols_of(x, a, b, br, lns, int(sys.argv[1]))
            if len(set(cols)) < len(cols):
                continue  # parallel edge
            key = frozenset(cols)
            if key in seen:
                continue
            seen.add(key)
            if not three_connected(cols):
                tag = "not 3-connected"
            else:
                tag = verdict(cols)
                if tag == "none":
                    tag = "3-connected, not graphic, none of four"
                    bad.append((i, a, b, br, lns))
            c[tag] += 1
        print(i, dict(c), flush=True)
        total += c
    print("total", dict(total))
    for x in bad[:20]:
        print(x)
