"""For the configurations with no F7, F7*, R10, R12 minor: are they graphic / 3-connected?"""
from collections import Counter
from bm import *
import graft44 as g


def dual_standard(a_rows, nb):
    """Dual of [I_r | A] is [I_nb | A^T]."""
    r = len(a_rows)
    return [1 << j for j in range(nb)] + [sum((a_rows[i][j] & 1) << j for j in range(nb)) for i in range(r)]


def graphic_dual(edges, n, name):
    """Cographic matroid M*(G)."""
    cols = [(1 << a) ^ (1 << b) for a, b in edges]
    basis, rest = [], []
    for c in cols:
        (basis if rank(basis + [c]) > len(basis) else rest).append(c)
    combo = {}
    for m in range(1 << len(basis)):
        v = 0
        for i, b in enumerate(basis):
            if m >> i & 1:
                v ^= b
        combo[v] = m
    a = [[combo[c] >> i & 1 for c in rest] for i in range(len(basis))]
    return Target(name, dual_standard(a, len(rest)))


K33s = graphic_dual(g.LINES, 6, "M*(K33)")
K5s = graphic_dual([(a, b) for a in range(5) for b in range(a + 1, 5)], 5, "M*(K5)")


def three_connected(cols):
    n, r = len(cols), rank(cols)
    for m in range(1, 1 << n):
        k = bin(m).count("1")
        if k > n // 2:
            continue
        x = [cols[i] for i in range(n) if m >> i & 1]
        y = [cols[i] for i in range(n) if not m >> i & 1]
        if rank(x) + rank(y) - r < min(2, k):
            return False
    return True


def matrix_of(WE, nb, grp, branch, lines, k):
    ts = 4 - k
    T_S = [('t', i) for i in range(ts)]
    Y = [('y', i) for i in range(len(grp))]
    W = [('w', i) for i in range(k)]
    yof = {w: i for i, gr in enumerate(grp) for w in gr}
    extra = [(W[a], W[b]) for a, b in WE] + [(W[w], T_S[t]) for w in range(k) for t in nb[w]]
    extra += [(W[w], Y[yof[w]]) for w in range(k)]
    name, edges = g.build(branch, lines, extra, W)
    T = [name[x] for x in T_S + W]
    return [(1 << a) | (1 << b) for a, b in edges] + [sum(1 << t for t in T)]


def classify(k, nones):
    c = Counter()
    for x in nones:
        cols = matrix_of(*x, k)
        co = minors_in(cols, [K33s]) or minors_in(cols, [K5s])
        c[("not graphic" if co else "graphic", "3-connected" if three_connected(cols) else "not 3-connected")] += 1
    return c


if __name__ == "__main__":
    import sys
    for k in map(int, sys.argv[1:]):
        nones = g.run(k)
        print(f"|W|={k} configurations with none of F7,F7*,R10,R12:", dict(classify(k, nones)), flush=True)
