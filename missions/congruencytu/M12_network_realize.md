# M12: realizing a network matrix in polynomial time (pure mathematics)

Lean counterpart: `Lean/Proofs/M12_NetworkRealize.lean` (never compiled). The recursion follows the idea of Schrijver §20.1 (from memory, book not consulted); the proofs below are self-contained. Promise version: `M` is known to be a network matrix; nothing is claimed for other inputs.

## 1. Vertices as row sets
Root nothing. For a tree vertex `x` let `v_x = {r : x is on the head side of arc r}`. A **realization** of the rows `S` is a family `V` of subsets of `S` with
1. `V ≠ ∅`, `|V| ≤ |S|+1`;
2. for each `r ∈ S` an **edge** `e_r ∈ V` with `r ∉ e_r` and `e_r ∪ {r} ∈ V` (tail, head);
3. for each column `a` sets `A, B ∈ V` with `M r a = [r∈B] − [r∈A]` for all `r ∈ S`.

**Bridge.** `M` is a network matrix iff all its rows have a realization. (⇒) Take `V = {v_x}`; distinct edges and bridges give 2. (⇐) Label `V` by `Fin(k+1)`. The bit `r` is constant along every edge except `r`, so every edge is a bridge, the graph is acyclic, has `k` edges on `k+1` vertices, and is a tree. In both directions a path from `v` to `w` crosses `r` with sign `[r∈w] − [r∈v]` (potential argument along a trail).

**Contraction.** For `T ⊆ S`, `{v ∩ T : v ∈ V}` realizes `T`: forgetting one row `r` identifies `e_r` and `e_r ∪ {r}`, so the size drops by at least 1. Down to `∅` this also gives `|V| = |S|+1`.

**Quadrant lemma (Q).** `u ≠ r`, `v ∈ V`, `[u∈v] ≠ [u∈e_r]` ⇒ `[r∈v] = [r∈e_u]`. Proof: contract to `{u,r}`; at most 3 vertices remain. The two edges already give the three points with `r`-bit `[r∈e_u]` or `u`-bit `[u∈e_r]`.

**(Z)** If `M u a = 0` and `M w a ≠ 0`, both ends of `a` have `u`-bit `[u∈e_w]`. (One end has `w`-bit `≠ [w∈e_u]`; use Q; both ends agree on `u`.)

**Reversal.** `v ↦ S \ v`, `(A,B) ↦ (S\B, S\A)` is again a realization, with all sides switched.

## 2. Classes, traces, nesting
Fix `u`. Join two rows `≠ u` if both are nonzero in a column with `M u a = 0`; the **classes** are the connected components on `S \ {u}`.
- (N1) A class is on one side of `u`: by Z, `[u∈e_x]` is constant on it. Likewise, for `r` outside the class `J`, `[r∈e_s]` is constant over `s ∈ J` (a linking column has entry 0 at `r`).
- `a` **hits** `J` if `M u a ≠ 0` and `a` is nonzero on `J`. `J` **hangs on** `I` if `r ↦ M u a · M r a` (`r ∈ I`) is the same for all `a` hitting `J`.
- (N2) Two different classes `I, J` on the same side are nested: `J` hangs on `I` or `I` on `J`. Proof: if some `s∈J, r∈I` have `[s∈e_r] ≠ [s∈e_u]` and some `r'∈I, s'∈J` have `[r'∈e_s'] ≠ [r'∈e_u]`, N1 gives both for the pair `(r', s)`, contradicting Q at the vertex `e_u`. So say `[s∈e_r] = [s∈e_u]` always. For `a` hitting `J` in `s`, Q (for `s,r`) shows that its end on the side of `J` has `r`-bit `[r∈e_s]`, and the other end has `[r∈e_u]`. Neither depends on `a`.
- (Order) `key(J) = 2·#{a hits J} + [J hangs on J]`. If `I, J` are nested and `key J ≤ key I`, then `J` hangs on `I`. Proof: suppose `I` hangs on `J`. If no column hits both, `J`'s columns are 0 on `I`. Otherwise every column hitting `I` hits `J`, so the hit sets are equal by the key, `J` hangs on `J`, hence by the key `I` hangs on `I`, i.e. `J` hangs on `I`.

## 3. The procedure `realize(S)`
1. If `S = ∅` return `{∅}`.
2. Look for `u ∈ S` with at least two classes.
3. **Split case.** Realize `{u} ∪ C` recursively for every class `C`. Choose a side for each class so that classes on the same side are nested (2-colour the graph of non-nested pairs; N2 says the true tree gives such a colouring). Start with `V = {∅, {u}}` and attach the classes in order of decreasing key:
   - reverse the realization `X` of `{u} ∪ C` if `C` is on the wrong side;
   - `ρ = e_u` in `X`; delete `u` from all members of `X`, giving `Y`;
   - `q ∈ V` = the common end, on the chosen side of `u`, of all columns hitting `C` (any vertex on that side if there are none);
   - `V := {v ∪ ρ : v ∈ V} ∪ {q ∪ y : y ∈ Y}`.
4. **Star case** (no such `u`). Colour the rows so that two nonzeros `M r a, M s a` of one column are equal iff the colours differ. With `c` = rows of colour 1, return `{c} ∪ {c Δ {r} : r ∈ S}`.

At the end label the `k+1` sets, look up `e_r` for each row and a pair `(A,B)` for each column.

## 4. Correctness
**Invariant while attaching.** `V` realizes `{u} ∪` (attached classes), and each attached row `r` has `u ∈ e_r` iff its chosen side is the head side.

- `q` exists: for columns `a, a'` hitting `C`, compare the ends on the chosen side. Rows on the other side: Q gives `[r∈e_u]` for both. Rows on the same side: by Order, `C` hangs on their class, and the far ends agree by Q, so the near ends agree.
- Gluing is right for every column: if `a` is 0 on `C`, use its ends in `V`; if `M u a = 0` and `a` is nonzero on `C`, it is 0 on all attached rows, so use its ends in `Y`; otherwise `a` leaves `V` at `q` and enters `Y` at `ρ` (Q in `X`), or the reverse. Size: `|V|+|Y|−1`, since `q ∪ ρ` is counted twice.
- Star case: in a true realization with three nonzeros `r,s,t` in one column, one of the rows separates the other two (otherwise by Q each end has at least two "right" bits among three, but every bit is right for exactly one end). That row has two classes. So columns have at most two nonzeros. Colouring exists: the parity of `|e_r|`. (`e_r, e_s` agree outside `{r,s}` by Z.) Each end of a column then differs from `c` in at most one row.

**Polynomial time.** Class sizes satisfy `Σ|C| = |S|−1`, and a split has at least two classes, so there are fewer than `2k+1` calls. Each call needs connected components, comparisons of columns, one 2-colouring, a sort, and searches among `k+1` vertices and their pairs. (Argued on paper only; not in Lean.)

## 5. Uniqueness and edge cases
- Realizations are not unique. The proof never uses a classification (Whitney 2-isomorphism), only these facts: the class structure is determined by `M`; any realization of `{u} ∪ C` has `C` on one side of `u`; reversal switches it. For this reason any choice of `u`, colouring, order among equal keys, and sub-realization works.
- Given `V`, the bits `[u∈e_r]` are unique, and so are the ends of a nonzero column. A zero column may be any loop.
- `k = 0`: `V = {∅}`, one vertex, all columns are loops. `n = 0`: every row is its own class; for `k ≥ 3` the split case applies, otherwise the star. Zero rows: isolated classes.

## 6. Evidence
A Python version of the procedure was run on 12,000 random network matrices (`k ≤ 8`, `n ≤ 9`, including `k = 0` and `n = 0`, random `u` order and colours). Every output was a valid realization. The script was in the session scratchpad and is not kept.

## 7. Where I stopped / next steps
**Update 2026-12-25:** the mathematics is now verified as `CongruencyTU.Network.network_realize` (see PLAN.md). The Lean sources are `Def_CongruencyTU_NetworkRealize.lean` and `M12_NetworkRealize_solution.lean`. The notes below describe the older, uncompiled draft. The remark on machine proofs (the choices are fixed by `Classical.choose`/`epsilon`) still applies.

- The Lean file contains a proof attempt for every lemma, with no added hypotheses. **It has never been compiled**, so none of it is verified; expect errors.
- I stopped during the name check. Still to grep: `Set.ncard_le_ncard`, `Bool.eq_false_iff`, `decide_eq_decide`, `Fintype.card_coe`, `not_iff_not`, `List.Perm.nodup_iff`, `IsTrans`; whether `fromEdgeSet_adj` takes its set explicitly; whether `le_top` accepts `completeGraph`.
- Likely trouble spots: `tauto` calls with many hypotheses; `generalize` of `Classical.epsilon` in `attach_spec` and `realize_spec`; `simp only [realizeAux]`; instance match for `insertionSort`.
- Next: finish the name check, one compile, fix. Then, for a machine: explicit subroutines for components, 2-colouring and lookup. The spec lemmas `glueAll_spec` and `star_realizes` accept any colouring meeting `GoodCol` / `StarCol`, but `realizeAux` itself fixes the choices by `Classical.choose`/`epsilon`, so a machine proof must restate the recursion for its own choices.
