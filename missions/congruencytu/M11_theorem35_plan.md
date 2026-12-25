# M11: Theorem 35 (network matrices, randomized): paper plan and reduction

Target: `CongruencyTU.theorem_35` (prove2.me theorem `d83aa50b-c778-4cec-a3cb-19483eb6fc04`), Nägele, Santiago, Zenklusen, arXiv:2109.03148v3, Section 4.1, pp.24–27 (PDF pp.25–28).

**Status (2026-12-25, branch `cloud/theorem-35`): SKETCH_ACCEPTED**, submission `9101473b-f257-4dbf-bb62-af9f64e9594a`.
- One proved child: Claim 37.
- Four open children: Theorem 38, Lemma 39, Lemma 36 (program), Theorem 11 (ii).

Lean sources:
- `Def_CongruencyTU_NetworkCCC.lean`: the definition module, published as `CongruencyTU_NetworkCCC`, id `6b1ad0ac-8430-5171-ab5d-219055f88de1`.
- `lean/NetCCC_children_statements.md`: the five child statements, verbatim.
- `lean/NetCCC_claim_37.lean`: the accepted proof of Claim 37.
- `lean/theorem_35_sketch.lean`: the accepted sketch.

## 1. Statement
For every modulus `m > 0`, `RandSolves` (footnote 4: infeasibility always detected, success probability `1 − 1/n`) holds for these CCTU instances:
- `min {c⊤x : Tx ≤ b, γ⊤x ≡ r (mod m), x ∈ ℤⁿ}`;
- `T` a network matrix;
- input size `|enc| + ‖c‖∞` (unary objective).

Answers: `[0]` (infeasible), `[1]` (unbounded), `2 :: x` (a minimizer).

## 2. The paper's proof (Section 4.1)
The chain is: CCTU (network `T`) → normalized CCTU → CCC with capacities `≤ m − 1` → poly many XLC → exact-cost perfect matching → random evaluation of a polynomial determinant.

1. **Observation 34 (p.23), normalization.**
   - Solve the relaxation `min {c⊤x : Tx ≤ b}`.
   - If it is unbounded (an integer ray `Tv ≤ 0`, `c⊤v < 0`), the CCTU problem is unbounded iff it is feasible (Lemma 72), so replace `c` by `0`.
   - Otherwise shift by an optimal solution `x₀`: `b' = b − Tx₀ ≥ 0`, `r' = r − γ⊤x₀`, and the origin is optimal for the relaxation.
   - Split `x = x⁺ − x⁻`. The constraint matrix becomes `[T, −T]`, still a network matrix.
2. **Theorem 11 (ii) (proximity, p.7).** The normalized problem has an optimal solution `x` with `d⊤x ≤ m − 1` for every `d` TU-appendable to the constraint matrix. In particular `0 ≤ x ≤ m − 1` and `|T_u x| ≤ m − 1` for every row `u`.
3. **Lemma 36 with Claim 37 (pp.25–26).** For the tree `(V, U)` and the digraph `(V, E)` of `T`, build the CCC network `U ∪ Ū ∪ Ē`:
   - capacities: `min{b'_u, m − 1}` on `U`, `m − 1` on `Ū` and `Ē`;
   - length `c` and weight `γ` on `Ē`, `0` elsewhere;
   - modulus `m`, residue `r'`.

   Claim 37:
   - a solution `x` with the bounds of step 2 gives a CCC circulation of the same length (send `x(e)` around the cycle `ē ∪ P_e`, then cancel 2-cycles);
   - conversely, every CCC circulation `f` gives the CCTU solution `x(e) = f(ē)` (cut argument: `T_u x = f(u) − f(ū)`).
4. **Lemma 39 (p.27).**
   - Reduce `η` modulo `m` and set `ℓ̃ = ℓ·m²|A| + η`. Since `Σ η f < m²|A|`, `ℓ̃(f)` determines both `ℓ(f)` and `Σ η f`.
   - The CCC optimum is the smallest `L` for which an XLC problem with target `L·m²|A| + km + r` (`0 ≤ k < m|A|`) is feasible. The paper uses binary search; `|ℓ(f)| ≤ m|A| max|ℓ|`.
5. **Theorem 38 [CGM92] (p.27).** XLC has a randomized algorithm in time `poly(|V|, max u, max |ℓ|)`.
   - Camerini, Galbiati and Maffioli reduce XLC to exact-cost perfect matching (arcs replicated by capacity, a bipartite gadget per vertex).
   - That problem is decided through the coefficient of `y^L` of a determinant whose entries are `y^{cost}` times independent variables, evaluated at random points (Schwartz–Zippel).
   - The search version is obtained by self-reduction and a final check.
   - The error is one-sided: a zero coefficient always evaluates to zero, so infeasibility is always detected.
6. **Proof of Theorem 35 (p.27).** Compose the steps. The time is `poly(m, |V|, |A|, max |c|)`, which is strongly polynomial for unary `c` and constant `m`.

## 3. Mathematics versus algorithms
| Piece | Kind | Lean child | Status |
|---|---|---|---|
| Claim 37 (both directions), for signed `x` with the split built into the arcs | mathematics | `NetCCC.claim_37` | **proved** (ACCEPTED, `baf3961a`) |
| Theorem 11 (ii), first existence clause | mathematics (deep) | `Supplement.theorem_11_ii` | open |
| Correctness of the reduction's answer (ray ⇒ unbounded; CCC minimizer ⇒ CCTU minimizer; infeasible CCC is impossible for a feasible instance) | mathematics | inside the sketch | **proved** |
| `RandSolves` monotone in the answer predicate | mathematics (bookkeeping) | inside the sketch | **proved** |
| TU-appendability of `±eᵢ` and `±T_u` | mathematics | inside the sketch | **proved** |
| Observation 34 + Lemma 36 as a program: recognize `T` (Lemma 32), solve the relaxation, build the CCC, call the CCC solver, map back | algorithmic | `NetCCC.lemma_36` | open |
| Lemma 39 as a program: an XLC solver gives a CCC solver | algorithmic (+ the arithmetic of `ℓ̃`) | `NetCCC.lemma_39` | open |
| Theorem 38 [CGM92]: randomized XLC solver (via exact perfect matching) | algorithmic, external | `NetCCC.theorem_38` | open |

## 4. The Lean reduction
`theorem_35 m hm` is obtained from `lemma_36 m hm (lemma_39 m hm theorem_38)`. That gives `RandSolves … ReducedOut`, which is turned into `RandSolves … SolvedOut` by monotonicity and the lemma `ReducedOut ⇒ SolvedOut` on feasible instances. The lemma is proved from Claim 37 and Theorem 11 (ii).

The child theorems:

| Name | prove2.me id | Status |
|---|---|---|
| `CongruencyTU.NetCCC.claim_37` | `6c6d1583-9cfe-5e22-a387-889027d775c0` | Proved |
| `CongruencyTU.NetCCC.theorem_38` | `40154758-ea6c-59a6-887e-c518a23cee41` | Open |
| `CongruencyTU.NetCCC.lemma_39` | `3be42d75-6fc8-5591-a805-b0fad6decbc0` | Open |
| `CongruencyTU.NetCCC.lemma_36` | `94f74008-f4f0-5823-9e63-8c009dff64b1` | Open |
| `CongruencyTU.Supplement.theorem_11_ii` | `4275a9c6-4526-5f2d-b058-9d6e86fb0433` | Open |

### Design decisions
- **The definition module** `CongruencyTU_NetworkCCC` defines:
  - `CircNet` and `IsCirc` (integral circulations, `0 ≤ f ≤ u`, conservation as out-flow = in-flow);
  - `CCCInst` and `XLCInst`, with their encodings and answers `1 :: f`;
  - `Realizes` (the body of `IsNetworkMatrix`);
  - `cccOf` (the Lemma 36 network with arcs `U, Ū, Ē, E`) and the map back `cccToX` (`x(e) = f(ē) − f(e)`);
  - `HasRay`, `RelOpt` and `ReducedOut`.
- **The arcs `E` with length `−c` and weight `−γ`** are the `Ē` arcs of the `−T` columns of the split `[T, −T]`. So `cccOf` is exactly the paper's network for the normalized problem, and `x` stays signed.
- **`ReducedOut` has three cases.** Case 3 (`[0]` together with an infeasible CCC for some realization and some relaxed-feasible `x₀`) makes `lemma_36` independent of the proximity theorem:
  - The program outputs `[0]` exactly when its CCC is infeasible, and that answer is certified by case 3.
  - That this cannot happen for a feasible instance is proved in the sketch, from Theorem 11 (ii) with `c = 0` and Claim 37 (ii).
  - Without case 3, `lemma_36` would only be true because of Theorem 11.
- **Algorithmic reductions are implications.**
  - `lemma_39 : ∀ m > 0, (XLC solver) → (CCC solver for m)`.
  - `lemma_36 : ∀ m > 0, (CCC solver for m) → (network CCTU solver with answer ReducedOut)`.

  This is the "can be reduced in strongly polynomial time" of the paper. Each prover may use the subroutine's program as a black box.
- **Sizes.**
  - XLC: `|enc| + |V| + max u + max |ℓ|`, from Theorem 38.
  - CCC: `|enc| + |V| + max |ℓ|`, from Lemma 39 (`poly(m, |V|, |A|, max |ℓ|)`; capacities are `≤ m − 1`).
  - CCTU: `|enc| + ‖c‖∞`, as in Theorem 35.
- **Number of variables.** It is `|A|` for XLC and CCC and `n` for CCTU. The CCC of Lemma 36 has `|A| = 2k + 2n ≥ n` arcs.

### Why the open children are true (notes for their provers)
- **`theorem_38`.**
  - CGM92 is Monte Carlo with one-sided error, so footnote 4 holds after amplification and a final check of the circulation found.
  - `|A| = 0`: only `f = ()` exists, so the answer is deterministic (`L = 0`).
  - `|L| > |A|·max u·max|ℓ|` is infeasible immediately.
- **`lemma_39`.**
  - Scanning `L` upwards (pseudo-polynomially many values for unary lengths) needs only one XLC call to succeed: the first feasible target `(L*, k)`. All earlier targets are infeasible and always answer `[0]`.
  - Coin bookkeeping: each call reads fresh coins. The first feasible call starts at a stopping time, which leaves its coins uniform. Alternatively, give each call a fixed coin block.
  - `|A| = 0` is deterministic.
- **`lemma_36`.** The program does the following.
  - It finds a realization (Lemma 32; `Network.network_realizeC` is the computable procedure).
  - It solves the relaxation over ℤ. `T` is TU, so an optimal face contains integer points; strongly polynomial via min-cost flow duality or Tardos.
  - If there is a ray, it uses `c' = 0` and any relaxed-feasible `x₀`.
  - It builds `cccOf tree arc (b − T x₀) c' γ m (r − γ⊤x₀)` (all capacities `≤ m − 1`, `‖ℓ‖∞ ≤ ‖c‖∞`) and calls the CCC solver.
  - It outputs `[0]` on `[0]`. On `1 :: f` it outputs `[1]` if there is a ray, else `2 :: (x₀ + cccToX f)`. Garbage output becomes `[0]`.
  - Infeasible instances always give `[0]`: a feasible CCC gives a feasible CCTU instance by Claim 37 (i), which is proved.
  - `n = 0` must be handled deterministically (probability 1 is required). `T` has no columns, `x₀ = ()`, the CCC has only the arcs `U, Ū` with length 0, and `f = 0` is a minimizer iff `r ≡ 0`.
  - Feasibility of the CCC does not depend on its lengths, so case 3 may be stated with `c`.
- **`theorem_11_ii`.** It is a verbatim conjunct of the published `Supplement.theorem_11`. The paper proves it in Section 2 (proximity via Lemma 7/8 and elementary vectors).

## 5. Next steps
1. `Supplement.theorem_11_ii` is the remaining mathematics. `lemma_7`, `lemma_8` and the published `IsElementary` may help.
2. `lemma_36` can be split further:
   - a strongly polynomial LP solver for network matrices (reusable for Theorem 40);
   - a RAM version of `network_realizeC`;
   - the glue.
3. `theorem_38` can be split into "XLC ⇒ exact-cost perfect matching" (graph construction) and "randomized exact perfect matching" (Mulmuley–Vazirani–Vazirani / CGM92 determinant).
