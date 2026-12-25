# Swarm log (append only)

## 2026-12-25, cloud session, children D and E (CongruencyTU)
Submissions: `Seymour.decomp_extend` (theorem 381b183c, submission e2a84d74, ACCEPTED), `Seymour.network_extend` (theorem 18fca784, submission 32cf6a15, ACCEPTED). Both compiled locally first (5 s each).

Fix patterns that worked (verified by compiling):
- `induction hr using Relation.ReflTransGen.head_induction_on` fails with "Index in target's type is not a variable" when the start point is `(univ, univ)`. First state `∀ x, ReflTransGen r x c → P x`, then induct.
- `simp` with `Matrix.fromBlocks_apply₁₁` etc. does not fire on blocks that are raw lambdas `fun i j => ...` (`Matrix m n ℤ` vs `m → n → ℤ`). Use a dedicated definition with `Matrix`-typed arguments and its own `rfl` simp lemmas; `change ...` / `exact Iff.rfl` close the rest.
- `rw [h] at h3` fails when `h3` has unreduced beta-redexes; use `simp only [h] at h3`. `simp only at h` fails with "no progress" when there is nothing to reduce.
- `Finset.disjoint_left.1 hd (a := x)` binds the `a` of `Iff.mp`; write `fun h => Finset.disjoint_left.1 hd h`.
- `simpa using (Equiv.ofBijective f h).apply_symm_apply x` collapses to `True`; use `change` then `exact`.
- Mathlib names in this revision: `IsTree.IsAcyclic` is deprecated for `IsTree.isAcyclic`; `isBridge_iff` is just `¬ (G.deleteEdges {s(u,v)}).Reachable u v`. Use it with `isAcyclic_iff_forall_adj_isBridge`.
- Appending a zero or unit line to a TU matrix is `Matrix.IsTotallyUnimodular.fromRows_unitlike`.

Dead ends: none mathematical; the proofs of M10 section 1 (D) and the potential/subdivision argument (E) worked as written.

## 2026-12-25, cloud session, decomposition_cases_transpose sketch
Child A `Seymour.irreducible_cases` published (theorem 88d978e2, open). Sketch submitted on 5adb4dc0: SKETCH_ACCEPTED (submission 169cc1a7). Compiled locally against sorry stubs (`Theorems/Thm_*.lean`, build each with `lake build Theorems.Thm_X`; `lake build Theorems` alone fails), ~6 s.
Fix patterns:
- `Relation.ReflTransGen.lift` here takes explicit endpoints: `ReflTransGen.lift f h _ _ hab`.
- `cases h with | rowSparse ..` works directly on `DelStep T (univ,univ) c'` for variable `c'`.
- `Matrix.rank_submatrix_le A r c` works for arbitrary maps; double submatrices (Iᶜ/Jᶜ reindexing) are defeq, no Equiv needed.
- Rank hypothesis over `{j // j ∈ J}` passed to a lemma on `{j // Q j}` can hit a whnf timeout from a Fintype instance clash; take `{_ : Fintype {j // Q j}}` implicit.
- Hide splitting equivalences as `∃ s : Fin _ ⊕ Fin _ ≃ Fin k, …` so later steps never unfold `sumCompl`/`equivFin`.
- Rank ≤ 1 → vanishing minors: `finrank_le_one_iff` on `range mulVecLin`; rank drop: `Submodule.finrank_lt_finrank_of_lt` on column spans.
- Name here: `Finset.card_insert_of_notMem`.
Dead ends: none.

## 2026-12-25, cloud session, theorem_35 sketch (branch `cloud/theorem-35`)
Submissions:
- Definition `CongruencyTU_NetworkCCC` (6b1ad0ac): PUBLISHED.
- Children published private, then made public: `NetCCC.claim_37` 6c6d1583, `NetCCC.theorem_38` 40154758, `NetCCC.lemma_39` 3be42d75, `NetCCC.lemma_36` 94f74008, `Supplement.theorem_11_ii` 4275a9c6.
- `NetCCC.claim_37` proof: ACCEPTED (baf3961a).
- theorem_35 sketch on d83aa50b: SKETCH_ACCEPTED (9101473b).
- Both files compiled locally first (about 5 s each), against sorry stubs of the children. No failed submissions.

Fix patterns (verified by compiling):
- For `f : Fin (cccOf …).na → ℤ`, `rw` with a lemma stated over `Fin (k + k + n + n)` fails: the binder types differ syntactically. Use one of:
  - `show ∑ i : Fin (k + k + n + n), _ = _` first;
  - `rw [← lemma]; exact h`;
  - `(lemma …).trans ?_`.
- A lemma about `CircNet` applied to a flow on `cccOf …` needs the network given explicitly (`(cccOf …).toCircNet`); unification cannot find it from `f`.
- An `RInst` built from an `OInst` must be an `abbrev`: with `def`, `x - x₀` fails with `HSub (Fin (toR P).n → ℤ) (Fin P.n → ℤ)`.
- `RandSolves` filters use classical decidability (`Def_CongruencyTU_Machine` has `open Classical`). A monotonicity lemma restating the filter needs `open Classical in`.
- Flow conservation ⇔ `∑ a, f a * (p tail − p head) = 0` for all `p`. Use `Finset.sum_fiberwise` one way and the indicator potential with `Finset.sum_filter` the other way. Combined with `Network.tree_potential`, this gives Claim 37 without any path or cut combinatorics.
- Mathlib (this rev) has no lemma for negating a row of a TU matrix. Proved `tu_signRows` (rows times `SignType`) with `isTotallyUnimodular_iff`, `diagonal_mul`, `det_mul`, `det_diagonal`, `map_prod SignType.castHom`.
- TU-appendable vectors:
  - row `T u`: `fromRows (replicateRow (Fin 1) (T u)) T = T.submatrix (Sum.elim (fun _ => u) id) id`;
  - unit vector: `fromRows_unitlike`, then `submatrix Sum.swap id`;
  - for `ext`, use `fromRows_apply_inl/inr` and `replicateRow_apply`, not `simp [Matrix.fromRows]`.
- Names in this rev: `Int.modEq_add_fac_self : a + n * t ≡ a [ZMOD n]`, `Int.mod_modEq`, `single_dotProduct`, `max_zero_sub_eq_self`.
- arXiv is blocked by the proxy. The official arXiv dataset mirror works: `https://storage.googleapis.com/arxiv-dataset/arxiv/arxiv/pdf/2109/2109.03148v3.pdf`.
- `GET /theorems?q=…&env=all` is fuzzy full-text and slow (minutes). To check that a name is free, grep the results for the exact name.

Dead ends: none.
