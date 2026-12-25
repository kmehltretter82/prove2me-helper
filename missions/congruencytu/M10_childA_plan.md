# M10 child A (`Seymour.irreducible_cases`): proof plan

2026-12-25. **Status: paused by the coordinator, unfinished.** Paper mathematics only. No Lean was written or compiled, and `Lean/Proofs/M10_ChildA.lean` does not exist yet.
Labels: **[P]** proof given here; **[T]** proof read in Truemper's book, only summarised here; **[C]** finite check run in Python; **[OPEN]** not proved or not checked.

Target: the statement in `M10_research_round4.md` §5.1. No counterexample was found; I found no reason to change the statement.

## 0. Sources
- K. Truemper, *Matroid Decomposition* (rev. ed.; the author permits free electronic distribution). I read the parts of Ch. 5-7 and 9-11 that are used below. It works with GF(2) matrices and pivots and covers the whole theorem: splitter theorem 7.2.1, induced separations 6.3.20/6.3.24, planarity 10.2.11, K5 splitter 10.3.1, "R10 or R12" 10.3.11, R10 splitter 11.3.2, R12 11.3.12, decomposition 11.3.14.
- S. Kingan, arXiv:1403.7757, Thm 1.1: another checklist for the R12 step (first pages read).
- Original: Seymour, *Decomposition of regular matroids*, JCTB 28 (1980). Not accessed. Geelen-Gerards, JGT 48 (2005) 74-84, a signed-graph proof of A3: not accessible, not used.

## 1. Language: binary codes instead of pivots
For C TU (k x n) let E = Fin k ⊕ Fin n and Z = ker [I | C mod 2] ≤ F2^E (the cycle space).
- Deletion Z\e: the words that are 0 at e. Contraction Z/e: restrict all words to E−e. Dual: Z^⊥. (Z\e)^⊥ = Z^⊥/e.
- λ(X) = dim Z − dim(Z ∩ F2^X) − dim(Z ∩ F2^{E−X}) = r(X) + r*(X) − |X|. It is symmetric, self-dual, submodular, and does not increase in minors.
- 3-connected: λ(X) ≥ min(2, |X|, |E−X|) for all X. Simple / cosimple: no nonzero word of weight ≤ 2 in Z / in Z^⊥.
- Graphic: E can be mapped to edges of a graph with cycle space Z. Regular: Z comes from a TU matrix. Regularity passes to minors and duals, and F7, F7* are not regular.

Advantage for Lean: minors and duality need no pivots or bases, only finite-dimensional subspaces.

**Dictionary lemmas (D).**
- D1. For X = (rows not in I) ∪ (columns J) or the like, λ(X) = the rank sum in child A. (Over GF(2) and ℚ the ranks of a TU matrix agree, because minors are 0, ±1.)
- D2. `∀ c', ¬DelStep C univ c'` ⇒ Z is simple and cosimple.
- D3. Z graphic and C TU ⇒ `IsNetworkMatrix C`; Z^⊥ graphic ⇒ `IsNetworkMatrix Cᵀ`. Needs: rows of C are a spanning tree; C and the network matrix have the same support; Camion's uniqueness of signings (Truemper 9.2.6: chordless cycles, entry sum mod 4); network matrices are closed under negating a line.
- D4. Z ≅ R10 ⇒ `SeymourCase2 C` (two standard forms up to permutation, then Camion).

**Code form of child A.** Z regular, simple, cosimple, not graphic, not cographic, not R10 ⇒ some X has |X|, |E−X| ≥ 4 and λ(X) ≤ 2.
If Z is not 3-connected, take X with λ(X) ≤ 1 and |X|, |E−X| ≥ 2. Simple + cosimple exclude |X| = 2 (r, r* = 2) and |X| = 3 (X would be a triangle and a triad, odd intersection). So both sides are ≥ 4. **[P]** From now on Z is 3-connected, called M.

## 2. Connectivity tools
- **C1 [P]** (Truemper 6.2.6). N 3-connected minor of a simple cosimple M, |M|−|N| ≤ 3, |N| ≥ 6 ⇒ M 3-connected. If λ(X) ≤ 1 with |X|,|E−X| ≥ 2, one side, say X, has ≤ 1 element of N, so |X| ≤ 4. Sizes 2, 3 as above; |X| = 4 needs r + r* ≤ 5, but r, r* ≥ 3.
- **C2 Bixby [P].** M 3-connected, e ∈ E. Then **D(e)**: every X with λ_{M\e}(X) ≤ 1 has a side with r* ≤ 1, or **K(e)**: every U with λ_{M/e}(U) ≤ 1 has a side with r ≤ 1. Otherwise take bad (X,Y) and (U,V). Submodularity gives λ_{M\e}(X) + λ_{M/e}(U) ≥ λ_M(X∩U) + λ_M(Y∩V) − 1, and the same for the other diagonal. So |X∩U| ≤ 1 or |Y∩V| ≤ 1, and |X∩V| ≤ 1 or |Y∩U| ≤ 1. Hence one of X, Y, U, V has ≤ 2 elements, which is a parallel pair of M\e or a series pair of M/e, impossible. D(e) ⇒ co(M\e) 3-connected; K(e) ⇒ si(M/e) 3-connected (small cases to be written out).
- **C3 [T]** Induced separations, Truemper 6.3.6-6.3.24.
- **C4 [T]** Splitter theorem 7.2.1 and chains 7.3.1 (via 6.4.1, which uses C3 with k = 2). Wheel theorem as a corollary, using that a 3-connected binary matroid with ≥ 6 elements has an M(W3) minor (5.2.11/5.2.15).

## 3. Finite facts
Checked **[C]** by exhaustive computation over GF(2) (regular = no F7, F7* minor):
- F1. R10 has no regular simple 1-element extension; R10 ≅ R10*. With C4: **R10 is a splitter** (this is A1).
- F2. M(K5) has none; all 15 regular cosimple coextensions of M(K5) have an M(K3,3) minor.
- F3. M(K3,3) has no regular cosimple coextension, and exactly 7 regular simple extensions: 6 graphic ones and R10.
- F4. R12 ≅ R12*. R12 has exactly 4 regular simple extensions. In Truemper's matrix (11.3.11) all four columns vanish on X1, in agreement with his (11.3.13).
- F5. Graft pictures: F7 = (K4, all), M*(K3,3) = (W4, rim), F7* = (K2,3, {3 middle nodes, one hub}), R10 = (K3,3, all 6); M*(K5) = K4 with one triangle subdivided, T = 3 midpoints + 1 corner.

**A2 (R12 minor ⇒ split) [T], partly [C].** C3 with N = R12 and its 6+6 split. F4 settles the 1-element cases. The 2-element cases (c.1), (c.2) of 11.3.12 were **not** checked by me **[OPEN check]**.

## 4. A3: M 3-connected regular, neither graphic nor cographic ⇒ R10 or R12 minor

A **graft** (G,T), |T| even, is the matroid M(G) plus a column that is the indicator of T. Contracting e = uv gives T' with uv ∈ T' iff exactly one of u, v ∈ T. So contraction loses 2 nodes of T if both ends are in T, else 0. Deletion keeps T. |T| = 2 is an ordinary edge.

### 4.1 T-lemma [P]
*G 3-connected simple, |T| ≥ 4 ⇒ (G,T) has an F7 or M*(K3,3) minor; so it is not graphic.*
Take a counterexample with fewest edges. |V| = 4 gives F7. For every edge e = uv use C2.
- If K(e), then |T'| ≤ 2, so u, v ∈ T and |T| = 4. If D(e), contract one edge at each end of degree 3 (our choice which); every choice must give |T'| ≤ 2.
- |T| ≥ 8 is impossible. If |T| = 6, then K(e) never holds, and D(e) must lose 4: both ends are cubic, and u, v and their four other neighbours are six distinct nodes, all in T. This holds for all edges, so G is cubic on 6 nodes without triangles, G = K3,3; but there si(G/e) = W4 is 3-connected, contradiction.
- |T| = 4: **(★)** every edge has both ends in T, or one end is cubic, in T, and its other two neighbours are in T. So nodes outside T are pairwise non-adjacent, and each t ∈ T has at most one neighbour outside T, and then exactly two in T. An outside node y has ≥ 3 neighbours, so there is only one. If y misses d ∈ T, then d is adjacent to a, b, c, and each of a, b, c needs exactly one more neighbour among a, b, c: impossible by parity. So y is adjacent to all of T and T induces a 4-cycle: (W4, rim) = M*(K3,3).

### 4.2 Nonplanar ⇒ one of four minors [P, given the wheel theorem]
*M 3-connected regular, not (graphic and cographic) ⇒ M has a minor M(K5), M(K3,3) or a dual of these.* Minimal M is not a wheel, so up to duality M\z is 3-connected and, by minimality, M\z = M(G) = M(H)*. M is a graft (G,T).
- |T| ≥ 4: 4.1.
- T = {x,y}: the stars of x, y in G are cycles C_x, C_y in H. If they share a node w of H, its star is a cycle F of G through x and y; split w along the two x-y arcs of F and join the halves by z. This shows M is cographic, contradiction. If they are disjoint, three disjoint C_x-C_y paths (Menger) give a prism minor of H, that is K5−xy in G, so M has an M(K5) minor.
No plane drawings and no Kuratowski theorem are used.

With F2 and C4 (M(K5) splitter): under the hypothesis of A3, M or M* has an M(K3,3) minor. R10, R12 are self-dual, so assume M does.

### 4.3 Reduction to grafts on 3-connected graphs [P, details to be written out]
Let M be minimal among 3-connected regular nongraphic matroids with an M(K3,3) minor. By C4 and F3 there is a chain from M(K3,3) whose first step is an extension. Choose the last extension a as late as possible. Then M\a = M(G), where G is a 3-connected graph G0 (with a K3,3 minor) with m distinct edges p_jq_j subdivided once, and all midpoints are in T. Write R = T ∩ V(G0); reversing a series pair adds {p_j,q_j} to R. By minimality and 4.1, M/b_j and M/y_j (the two halves of edge j) are graphic, which means that after reversals their T has ≤ 2 nodes.
- m = 1 and m = 2: a parity computation gives a contradiction. m ≥ 4: M/b_j still has ≥ 3 midpoints and is nongraphic, contradiction.
- m = 3: the three edges form a triangle Δ of G0, and T = 3 midpoints + 1 corner.
- m = 3, continued: let S be a K3,3-subdivision in G0. By minimality and C2 no node lies off any S, there is no chord joining two nodes of one line of S, and every edge outside S is in Δ. So G0 is one of finitely many graphs. **[OPEN check]** Show that each resulting M contains R10 or R12, or is not minimal.
- m = 0: 4.4.

### 4.4 Grafts (G,T), G 3-connected with a K3,3 minor, |T| ≥ 4, M minimal
Let S be a K3,3-subdivision in G and W = V(G)∖V(S). An edge with an end in W can be deleted or contracted without losing K3,3, so C2 applies as in 4.1.
- **W-claim [P].** If W ≠ ∅, then |T| = 4, W ⊆ T, and each v ∈ W is cubic with exactly two neighbours in T and one outside T. (Three neighbours in T gives F7*.) So |W| ≤ 4 and each v ∈ W has its non-T neighbour in S.
- **W = ∅ for S with |W| minimal [OPEN].** Rerouting S through W shows: if a path in W joins two nodes of one line of S, the nodes strictly between them on that line are nonempty in number and all in T. By the W-claim only few adjacency patterns of W remain (|W| = 1; 2, three types; 3, two types; 4, a 4-cycle), each a finite check on S + W.
  - |W| = 1 **[C]**: 515 graft configurations up to symmetry, attachments not all on one line. 435 + 41 contain F7, 28 contain R12, and **11 contain none** of F7, F7*, R10, R12. The 11 are exactly those where t ∈ T lies strictly between the two T-neighbours of v on one line.
  - In those 11 the W-claim for the rerouted S gives N(t) = {x,y,w'}: a 4-cycle v x t y inside T, with one more exit at v and one at t. Adding t's exit should settle them **[OPEN check]**.
  - |W| = 2, 3, 4: **not run [OPEN check]**.
  - An earlier variant that kept a T-node inside a path from v to S is useless: all 69 cases are "none", because reversing a series pair makes them graphic. Use the W-claim (W ⊆ T, attachments directly on S) instead of paths.
- **No local chords [P, given the previous item for the rerouted S].** If chords ab join nodes of one line, some node strictly under a chord has an edge leaving that line (otherwise the ends of a maximal union of overlapping chords form a 2-cut). Reroute S along that chord; this node is then in W with attachments not all on one line.
- **End [P for the list, OPEN check for the verdicts].** Now V(G) = V(S) and no chord is local, so co(G\e) is 3-connected for every chord e (Truemper 10.3.8). The T-count leaves:
  1. no chord: K3,3 with |T| = 6 (R10) or |T| = 4 (nonregular, F3);
  2. |T| = 6: one chord uv between interior nodes of two disjoint lines, T = u, v and the four ends;
  3. |T| = 4, one chord uv, u and v interior on two lines from o, T = {u, v, other neighbours of u and v};
  4. |T| = 4, each chord has a cubic interior end in T whose two line-neighbours are in T; at most 2 chords.

## 5. Assembly
Code form ⇐ C1, A1 (F1 + C4), A2, A3: a 3-connected M that is neither graphic nor cographic has an R10 minor (then M ≅ R10) or an R12 minor (then it splits 6+6 or larger). Child A ⇐ code form + D1-D4.

## 6. Size estimates (guesses, Lean lines, not based on any compiled code)
| Item | Lines |
|---|---|
| codes, minors, dual, λ, C1 | 500-800 |
| C2 Bixby with si/co | 300-500 |
| C3 induced separations | 600-900 |
| C4 splitter + wheel theorem | 800-1200 |
| D1-D4 | 700-1000 |
| F1-F4 finite checks without `native_decide` | 400-800 |
| A2 | 300-600 |
| 4.1 T-lemma | 300-500 |
| 4.2 | 400-600 |
| 4.3 | 500-800 |
| 4.4 | 1000-1800 |
| total | about 6000-9500 |

This is a large project, not a single child theorem. C1, C2 and 4.1 are the best self-contained starting points.

## 7. Where I stopped / next steps
Stopped in 4.4, before the checks for |W| ≥ 2. Nothing is in Lean.
1. Run the remaining finite checks: 4.4 (|W| = 2, 3, 4; the 11 leftover cases with t's exit; end cases 2-4), 4.3 (triangle case), A2 (the 2-element cases). If a case contains none of the four matroids, the argument there needs another idea; the fallback is Truemper's proof of 10.3.11.
2. Write out in full: "small cases" in C2, the parity computation for m = 1, 2 in 4.3, C3 and C4 (now only cited).
3. Check the statement of D1 for the exact set X in child A, and Truemper's R12 matrix against the R12ˢ of the round-4 note.
4. Then create `Lean/Proofs/M10_ChildA.lean`: code definitions, statements of C1-C4, A1-A3, D1-D4, top theorem with the rest as hypotheses; prove C1 first.

The check scripts were in a session scratch directory that is no longer available. They are short to rewrite: columns as integers over GF(2); test for a minor N by contracting r(M) − r(N) elements in all ways, simplifying, and comparing restrictions with N.
