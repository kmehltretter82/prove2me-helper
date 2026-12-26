"""The 5x5 and 6x6 integer matrices used in the children: TU, matroid type, 3-connectivity."""
from fractions import Fraction
from itertools import combinations
from bm import *
from classify import K33s, three_connected


def det(m):
    m = [[Fraction(x) for x in r] for r in m]
    n, d = len(m), Fraction(1)
    for c in range(n):
        p = next((r for r in range(c, n) if m[r][c]), None)
        if p is None:
            return 0
        if p != c:
            m[c], m[p] = m[p], m[c]
            d = -d
        d *= m[c][c]
        for r in range(c + 1, n):
            f = m[r][c] / m[c][c]
            m[r] = [a - f * b for a, b in zip(m[r], m[c])]
    return d


def is_tu(a):
    k, n = len(a), len(a[0])
    return all(det([[a[i][j] for j in J] for i in I]) in (-1, 0, 1)
               for s in range(1, min(k, n) + 1)
               for I in combinations(range(k), s) for J in combinations(range(n), s))


baseR10 = [[1, -1, 0, 0, -1], [-1, 1, -1, 0, 0], [0, -1, 1, -1, 0], [0, 0, -1, 1, -1], [-1, 0, 0, -1, 1]]
R12s = [[1, 1, 1, 0, 0, 0], [1, 1, 0, 1, 0, 0], [1, 0, 0, 0, 1, 0],
        [0, 1, 0, 0, 0, 1], [0, 0, 1, 0, -1, -1], [0, 0, 0, 1, -1, -1]]
K33g = Target("M(K33)", [(1 << a) | (1 << b) for a in (0, 1, 2) for b in (3, 4, 5)])
for name, a in [("baseR10", baseR10), ("R12s", R12s)]:
    cols = from_standard(a, len(a[0]))
    print(name, "TU", is_tu(a), "3-connected", three_connected(cols),
          "minors", sorted(minors_in(cols, [F7, F7s]) | minors_in(cols, [R10]) | minors_in(cols, [K33g]) | minors_in(cols, [K33s])))
