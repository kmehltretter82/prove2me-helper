"""Plan section 4.3 (triangle case) and section 4.4 end cases 2-4."""
from collections import Counter
from itertools import combinations
from bm import *
from classify import K33s, K5s, three_connected

LINES = [(a, b) for a in (0, 1, 2) for b in (3, 4, 5)]


def subdivided(points):
    """K33 with the listed interior points (line index), in order; returns n, edges, ids."""
    on = {}
    ids = []
    n = 6
    for e in points:
        on.setdefault(e, []).append(n)
        ids.append(n)
        n += 1
    edges = []
    for e, (u, v) in enumerate(LINES):
        path = [u] + on.get(e, []) + [v]
        edges += list(zip(path, path[1:]))
    return n, [frozenset(x) for x in edges], ids


def graft(edges, T):
    return [sum(1 << v for v in e) for e in edges] + [sum(1 << t for t in T)]


def verdict(cols):
    got = minors_in(cols, [F7s]) or minors_in(cols, [F7]) or minors_in(cols, [R10, R12])
    if got:
        return ",".join(sorted(got))
    if not (minors_in(cols, [K33s]) or minors_in(cols, [K5s])):
        return "graphic"
    return "NOT GRAPHIC, none of four, 3-connected=%s" % three_connected(cols)


def g3(n, edges):
    for cut in combinations(range(n), 2):
        rest = [v for v in range(n) if v not in cut]
        seen, st = {rest[0]}, [rest[0]]
        while st:
            x = st.pop()
            for e in edges:
                if x in e and not e & set(cut):
                    for y in e:
                        if y not in seen:
                            seen.add(y)
                            st.append(y)
        if len(seen) < len(rest):
            return False
    return True


def all_points(m):
    """Multisets of m line indices (positions of m interior points)."""
    def go(k, start):
        if k == 0:
            yield []
            return
        for e in range(start, 9):
            for r in go(k - 1, e):
                yield [e] + r
    yield from go(m, 0)


def triangle_case():
    c, seen = Counter(), set()
    for m in range(4):
        for pts in all_points(m):
            n, edges, ids = subdivided(pts)
            for extra_br in combinations(range(6), 3 - m):
                tri = ids + list(extra_br)
                delta = [frozenset(p) for p in combinations(tri, 2)]
                G0 = edges + [d for d in delta if d not in edges]
                if not g3(n, G0):
                    continue
                G, mids = list(G0), []
                for i, d in enumerate(delta):
                    a, b = sorted(d)
                    G.remove(d)
                    G += [frozenset((a, n + i)), frozenset((n + i, b))]
                    mids.append(n + i)
                for corner in tri:
                    cols = graft(G, mids + [corner])
                    key = frozenset(cols)
                    if key not in seen:
                        seen.add(key)
                        c[verdict(cols)] += 1
    print("4.3 triangle case:", dict(c), flush=True)


def end_cases():
    # case 2: chord between interior nodes of two disjoint lines, T = its ends and the 4 line ends
    c = Counter()
    for i, j in combinations(range(9), 2):
        if set(LINES[i]) & set(LINES[j]):
            continue
        n, edges, (u, v) = subdivided([i, j])
        c[verdict(graft(edges + [frozenset((u, v))], [u, v, *LINES[i], *LINES[j]]))] += 1
    print("end case 2:", dict(c), flush=True)
    # case 3: chord between interior nodes of two lines from o, T = u, v and their far ends
    c = Counter()
    for i, j in combinations(range(9), 2):
        common = set(LINES[i]) & set(LINES[j])
        if not common:
            continue
        o = common.pop()
        a, = set(LINES[i]) - {o}
        b, = set(LINES[j]) - {o}
        n, edges, (u, v) = subdivided([i, j])
        c[verdict(graft(edges + [frozenset((u, v))], [u, v, a, b]))] += 1
    print("end case 3:", dict(c), flush=True)
    # case 4: at most 2 chords, each with a cubic interior end in T whose line neighbours are in T
    for nch in (1, 2):
        c, seen = Counter(), set()
        for m in range(1, 2 * nch + 1):
            for pts in all_points(m):
                n, edges, ids = subdivided(pts)
                on = [set(LINES[e]) | {w for w, f in zip(ids, pts) if f == e} for e in range(9)]
                chords = [frozenset(p) for p in combinations(range(n), 2)
                          if not any(set(p) <= s for s in on)]
                for ch in combinations(chords, nch):
                    used = [v for e in ch for v in e]
                    if any(v not in used for v in ids):
                        continue
                    G = edges + list(ch)
                    nbr = {v: [w for e in edges if v in e for w in e if w != v] for v in ids}
                    for T in combinations(range(n), 4):
                        good = [v for v in ids if v in T and used.count(v) == 1 and set(nbr[v]) <= set(T)]
                        if not all(any(v in good for v in e) for e in ch):
                            continue
                        cols = graft(G, T)
                        key = frozenset(cols)
                        if key not in seen:
                            seen.add(key)
                            c[verdict(cols)] += 1
        print(f"end case 4, {nch} chord(s):", dict(c), flush=True)


if __name__ == "__main__":
    triangle_case()
    end_cases()
