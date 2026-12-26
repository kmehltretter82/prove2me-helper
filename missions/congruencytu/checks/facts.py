"""Sanity checks of the matrices used (plan section 3, F1 and F4)."""
from bm import *

def simple_extensions(cols, r):
    return [v for v in range(1, 1 << r) if v not in cols]

for name, cols, r in [("R12", R12_COLS, 6), ("R10", [(1 << a) | (1 << b) for a, b in K33] + [63], None)]:
    if r is None:
        # change coordinates: drop node 5 (columns live in the even-weight space)
        cols, r = [c & 31 for c in cols], 5
    print(name, "rank", rank(cols), "F7/F7* minors:", minors_in(cols, [F7, F7s]))
    reg = [v for v in simple_extensions(cols, r) if not minors_in(cols + [v], [F7, F7s])]
    print(name, "regular simple 1-element extensions:", len(reg))
