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
