# M12 blueprint: `CongruencyTU.theorem_40` (transposed network matrices)

Written 2026-12-25, nothing compiled. Lean file: `Lean/Proofs/M12_Blueprint.lean`. It holds the
children as `def … : Prop`, plus `theorem_40_of_children`, the short reduction.

Canonical statement: `canonical_snapshot/live-2026-12-22/CongruencyTU.theorem_40.lean`.

```
∀ m, IsPrimePow m → DetSolves OInst.enc (fun P => P.enc.length)
  (fun P => P.Valid ∧ P.m = m ∧ IsNetworkMatrix P.T.transpose) OInst.CorrectOut
```

Two points to keep in mind:
- The network structure is not part of the input. Lemma 32 (recognition) is needed.
- `CorrectOut` covers infeasible `[0]`, unbounded `[1]` and optimum `2 :: x`.

## 1. Paper proof (arXiv 2109.03148v3, §4.2, pp. 27–33)

- Obs. 34: normalize, so that 0 is an optimal solution of the relaxation and `b ≥ 0`.
- Cor. 44 (Lemmas 41–43): reduce to a Constrained Tree Cuts (CTC) instance on the tree `(V, U)`.
  - The columns of `T` are the tree arcs `U`, and the rows of `T` are extra arcs `A`.
  - `x = Σ χ^{δ⁺(S_i)}`.
  - `α(v) = γ(δ⁺v) − γ(δ⁻v)`.
- Lemma 45 (uncrossing to a chain) and Lemma 46 (via Theorem 11, chain length `ℓ ≤ m−1`).
- Lemma 48: CCSM on `N = (m−1)` copies of `V`. The lattice is given by implications, and the
  objective `f` is modular.
- Theorem 47 = NSZ19, Theorem 1.1, extended to general weights γ by copying elements.

## 2. Formal route (simpler than the paper: potentials instead of CTC and uncrossing)

Let `Tᵀ` be realized by `(tree, arc)` with `n` tree arcs on `V = Fin (n+1)`.

1. **Normalize** (`TUSolver`, i.e. the `m = 1` CCTU solver) on `(T, b, c)`:
   - `[0]`: the relaxation is infeasible, so output `[0]`.
   - `[1]`: the relaxation is unbounded. There is an integral ray `v` with `Tv ≤ 0` and
     `c⊤v < 0`: the contrapositive of `M13.lower_bound_of_no_ray`, an existence argument only.
     So `P` is feasible iff it is unbounded (`x + t·m·v`). Rerun the steps below with `c := 0`,
     where any relaxation-feasible `x0` is a minimizer (one more `TUSolver` call with `c = 0`,
     or the public `RowSolver`). Output `[0]` if that instance is infeasible, else `[1]`.
   - `2 :: x0`: substitute `x = x0 + x'`. Then `b' = b − T x0 ≥ 0` and `r' = r − γ⊤x0`.
2. **Potentials** (`TreePotential`):
   - Every `x' ∈ ℤ^U` equals `p(tail u) − p(head u)` for some `p : V → ℤ` with `p 0 = 0`.
   - Row `a` of `T` is `t_{vw}` for `arc a = (v, w)`, because row `a` of `T` is column `a` of
     `Tᵀ`, which is `pathSign … (arc a)`.
   - So `t_{vw}⊤x' = p v − p w`. The inequality system becomes difference constraints
     `p v − p w ≤ b'_a`.
3. **Proximity** (`CostProximity` + `NetworkTU`):
   - `t_{vw}` is TU-appendable for every pair `v, w ∈ V`: `fromRows (replicateRow t_vw) T` is
     the transpose of the network with arc `(v, w)` appended. Use `NetworkTU` and
     `Matrix.IsTotallyUnimodular.transpose`.
   - So for every feasible `y` there is a feasible `z` with `c⊤z ≤ c⊤y` and
     `|p_z v − p_z w| ≤ m−1` for all `v, w`.
   - Shift `q = p_z − min p_z ∈ [0, m−1]^V`. This leaves `x'` unchanged.
   - Lemma 45 (uncrossing) is not needed here. The threshold sets `{q ≥ i}` form a chain
     automatically.
4. **Closure instance `Q`** (Lemma 48 without the δ⁻ = ∅ condition, since `x` is free):
   - Variables: `y_{v,i}` for `v ∈ V` and `i ∈ [1, m−1]`, so `(n+1)(m−1)` variables. They encode
     `q v = Σ_i y_{v,i}`.
   - Rows, each of them `0`, `e−e`, `e` or `−e`:
     - `e_i ≤ 1` and `−e_i ≤ 0`;
     - `y_{v,i+1} − y_{v,i} ≤ 0` (chain);
     - `y_{v,i} − y_{w,i−b'_a} ≤ 0` for each arc `a = (v, w)` with `i − b'_a ≥ 1`. Given the
       chain, this is equivalent to `q v − q w ≤ b'_a`: take `i = q v`, and use `q w ≥ 0` when
       `q v ≤ b'_a`.
   - Objective: `Σ_u c_u (y_{tail u, i} − y_{head u, i})` summed over `i`, i.e. `c⊤x'`.
   - Weights: `γ'(v,i) = α(v) = Σ_u γ_u ([tail u = v] − [head u = v])`. Residue `r'`.
   - When `m − 1 = 0` the instance is impossible, since `IsPrimePow m` forces `m ≥ 2`.
   - On the infeasible-relaxation branch, emit a fixed trivial closure instance, e.g. `n = 0`,
     one zero row with `b = −1`.
5. **Decode** (post-processor):
   - Rerun step 1 deterministically, which gives the same `x0`.
   - Read the answer for `Q`:
     - `[0]`: output `[0]`.
     - `2 :: y`: set `q v = Σ_i y_{v,i}` and `x = x0 + (q tail − q head)_u`, and output
       `2 :: x`.
     - `[1]` cannot happen, because `Q` is bounded.
   - Correctness:
     - Every feasible `y` gives a feasible `x` with the same cost (step 4).
     - Every feasible `x` is dominated by one in the image (step 3).
     - So the minimizer of `Q` maps to a minimizer of `P`, and `Q` is infeasible iff `P` is.
6. **Machine glue** (`DetCompCall`): pre-process, then the `ClosureSolver` call, then
   post-process.
   - `|enc Q| = O(m² · (n+1)² · |A|)`, which is polynomial for fixed `m`.
   - The rows are listed explicitly: `(n+1)(m−1)·2` bounds, `(n+1)(m−2)` chain rows, and at most
     `k(m−1)` arc rows.

## 3. Children (exact Lean in `Lean/Proofs/M12_Blueprint.lean`, platform definitions only)

| Child | Content | Status | Difficulty |
|---|---|---|---|
| `DetCompCall` | pre-process → one solver call → post-process on `pack [enc a, answer]`; sizes are the true encoding lengths | new. Provable from compiled `Ram.Pipe` (`seqP_spec`, `catP_spec`, `idP_spec`), `Gen.genP_spec` + `wrapG`/`oneG`/`dropWrapG`, mirroring `Ram.M09Stage.wrapTruncP_spec`/`stageP_spec`. Needs a `DetSolves`(size = \|enc\|) ↔ `DetRunOK` bridge (bits `q(σ+\|I\|) ≤ q(2σ)` by `input_size`, `eval_mono`) | medium, ~300 lines. The tooling is not public, so the platform proof needs the Pipe/Gen chain (see the M09 upload plan) |
| `ClosureSolver` | Theorem 47 / NSZ19 for a linear objective over a ring family `{0,1}`-polytope, prime-power `m` | new, nothing local | **very hard**. NSZ19 (SODA'20, about 20 pages, combinatorial number theory for prime powers, enumeration `\|N\|^{2m+O(1)}`) plus a RAM implementation. Weeks to months. The real bottleneck. |
| `ReduceToClosure` | steps 1–5 as two `DetSolves` (pre/post) plus a size polynomial; `Link` is existential | new | hard. The math is steps 2–5 and the machines are built with the Gen compiler. Uses the second-level children below |
| `TUSolver` | `m = 1` CCTU: infeasible / unbounded / integral LP minimizer (Tardos) | new. Locally only the row-objective `M03P.RowSolver` (public) and the unproved general `M03.LPSpec` exist; Tardos pieces are in `M03_TardosLoop`/`M03TardosRound*` | hard. It is also needed by theorem_35 and theorem_52 (normalization), so it is worth one shared public child |
| `NetworkRealize` | Lemma 32: output `(tree, arc)` realizing a network matrix | new. `SeymourOut` (theorem_14 child) outputs only tags, not trees | hard (Bixby–Cunningham / Schrijver §20). Shared with theorem_35 |
| `NetworkTU` | `IsNetworkMatrix M → M.IsTotallyUnimodular` | new, nothing local (`M13_CoreReplay` carries TU as an assumption) | medium. Classical (Schrijver Thm 19.3), pure math, about 300–600 lines with `pathSign` walks |
| `CostProximity` | Theorem 11, one residue, with cost control | **proved locally, not compiled**: `CongruencyTU.M13.cost_proximity` + `costProximity_of` in `Lean/Proofs/M13_Proximity.lean`, using the public `lemma_7` and `lemma_8` | done modulo compile |
| `TreePotential` | Lemma 42: telescoping along the tree path; every `x` is a potential difference | new | medium (walk induction on `pathSign`; uniqueness of tree paths `SimpleGraph.IsTree.existsUnique_path`) |

Results already public or proved locally that are not used directly:
- `lemma_21` and `lemma_25` (public). They are the M03/M06 row-solver and pattern machinery for
  theorem_22, not for theorem_40. `RowSolver` can serve as the feasibility LP in step 1 when
  `c = 0`.
- `M13.lower_bound_of_no_ray` and `M13.exists_relaxed_min` (local, not compiled) give the
  mathematical side of the `TUSolver` case split.
- `CongruencyTU.Seymour.decomposition_algorithm` (Open) does not give a tree.

## 4. The reduction `theorem_40 ⇐ DetCompCall ∧ ReduceToClosure ∧ ClosureSolver`

The reduction is in the Lean file, about 15 lines, not compiled.
- It applies `DetCompCall` with `α = β = OInst`, `GoodA = GoodB = CorrectOut`.
- Size polynomial `X + r + 1`.
- Two helper lemmas: `enc_length_pos` (`|enc P| ≥ 3`) and `correctOut_length`
  (`|o| ≤ |enc Q| + 1`).
- Compile risks:
  - unification of the `_` domains with `hpre`/`hpost`, which are only beta-equal;
  - `simp only` + `omega` in the two length lemmas.

  If the domains fail to unify, give `DomA` and `DomB` explicitly as lambdas.

Changes from the interrupted version:
- `DetCompCall` now uses true encoding lengths as sizes, so it is provable by `Pipe.seqP_spec`,
  whose bounds are in `|I|`. The old generic `sizeA` was not compatible with the `DetRunOK`
  tooling.
- `DetCompCall` now requires nonempty inputs. `seqP_spec` needs `1 ≤ |I|`.
- The solver-output bound in `DetCompCall` is now measured in `|enc b|`, as `seqP_spec`'s `l₂`
  requires.
- `ReduceToClosure`'s post-processor size is `(pack [P.enc, o]).length`, to match.
- `DiffRowsTU` is dropped (unused: `ClosureSolver` does not require `Valid`). `NetworkTU` is added.

## 5. Honest estimate

- **Locally checkable soon:** the reduction (this file), `DetCompCall` (days, tooling exists),
  `CostProximity` (compile only), `TreePotential` and `NetworkTU` (days each).
- **Hard, but within reach with the existing Gen compiler:**
  - the `ReduceToClosure` pre/post programs and their correctness math (steps 2–5), 1–2 weeks;
  - `TUSolver`, which builds on the M03 Tardos work and is shared with theorem_35 and
    theorem_52;
  - `NetworkRealize`, an algorithmic graph theory formalization, also shared.
- **Out of reach for now:** `ClosureSolver` (NSZ19). theorem_40 stays conditional on it. A
  sketch upload of `theorem_40 ⇐ {DetCompCall, ReduceToClosure, ClosureSolver}` is feasible
  (platform-only imports) once the file compiles. It turns the open problem into three honest
  children, one of which is a separate published paper.
