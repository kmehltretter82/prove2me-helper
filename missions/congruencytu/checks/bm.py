"""Binary matroids as lists of nonzero GF(2) columns (ints), and a minor test."""
from functools import lru_cache
from itertools import combinations


def rank(vs):
    basis = {}
    r = 0
    for v in vs:
        while v:
            h = v.bit_length() - 1
            if h in basis:
                v ^= basis[h]
            else:
                basis[h] = v
                r += 1
                break
    return r


def reducer(cs):
    """Linear map with kernel span(cs): reduction modulo a fully reduced basis."""
    basis = {}
    for v in cs:
        for h, b in basis.items():
            if v >> h & 1:
                v ^= b
        assert v, "contraction set must be independent"
        h = v.bit_length() - 1
        for k in basis:
            if basis[k] >> h & 1:
                basis[k] ^= v
        basis[h] = v

    def red(v):
        for h, b in basis.items():
            if v >> h & 1:
                v ^= b
        return v
    return red


class Target:
    def __init__(self, name, cols):
        self.name, self.n, self.r = name, len(cols), rank(cols)
        # choose a basis; express every other column as a subset of it
        basis = []
        for c in cols:
            if rank(basis + [c]) > len(basis):
                basis.append(c)
        combo = {}
        for m in range(1, 1 << self.r):
            v = 0
            for i in range(self.r):
                if m >> i & 1:
                    v ^= basis[i]
            combo[v] = m
        others = [combo[c] for c in cols if c not in basis]
        # due[i]: non-basis elements determined once basis images 0..i are chosen
        self.due = [[m for m in others if m.bit_length() - 1 == i] for i in range(self.r)]

    def embeds(self, elems):
        """Is the target a restriction of the simple binary matroid `elems`?"""
        if len(elems) < self.n or rank(elems) < self.r:
            return False
        es = set(elems)
        img, used, span = [], set(), {0}

        def go(i):
            if i == self.r:
                return True
            for b in elems:
                if b in span or b in used:
                    continue
                img.append(b)
                new = []
                ok = True
                for m in self.due[i]:
                    v = 0
                    for j in range(i + 1):
                        if m >> j & 1:
                            v ^= img[j]
                    if v not in es or v in used or v in new or v == b:
                        ok = False
                        break
                    new.append(v)
                if ok:
                    added = [s ^ b for s in span]
                    span.update(added)
                    used.add(b)
                    used.update(new)
                    if go(i + 1):
                        return True
                    span.difference_update(added)
                    used.discard(b)
                    used.difference_update(new)
                img.pop()
            return False
        return go(0)


def minors_in(cols, targets):
    """Names of the targets that occur as minors of the matroid on `cols`."""
    r = rank(cols)
    found = set()
    for k in sorted({r - t.r for t in targets if t.r <= r}):
        todo = [t for t in targets if r - t.r == k]
        seen = set()
        for cs in combinations(range(len(cols)), k):
            cv = [cols[i] for i in cs]
            if rank(cv) < k:
                continue
            red = reducer(cv)
            simp = frozenset(x for x in map(red, cols) if x)
            if simp in seen:
                continue
            seen.add(simp)
            elems = sorted(simp)
            for t in list(todo):
                if t.embeds(elems):
                    found.add(t.name)
                    todo.remove(t)
            if not todo:
                break
    return found


def from_standard(a_rows, nb):
    """[I | A] with A given as a list of rows of 0/1."""
    r = len(a_rows)
    return [1 << i for i in range(r)] + [sum((a_rows[i][j] & 1) << i for i in range(r)) for j in range(nb)]


F7 = Target("F7", list(range(1, 8)))
F7s = Target("F7*", from_standard([[0, 1, 1], [1, 0, 1], [1, 1, 0], [1, 1, 1]], 3))
# R10 as the graft (K33, all six nodes)
K33 = [(a, b) for a in (0, 1, 2) for b in (3, 4, 5)]
R10 = Target("R10", [(1 << a) | (1 << b) for a, b in K33] + [63])
R12_A = [[1, 1, 1, 0, 0, 0], [1, 1, 0, 1, 0, 0], [1, 0, 0, 0, 1, 0],
         [0, 1, 0, 0, 0, 1], [0, 0, 1, 0, 1, 1], [0, 0, 0, 1, 1, 1]]
R12_COLS = from_standard(R12_A, 6)
R12 = Target("R12", R12_COLS)
FOUR = [F7, F7s, R10, R12]
