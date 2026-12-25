# Child theorems of the theorem_35 sketch

Verbatim as published on prove2.me: each block is the preamble followed by the formal statement, i.e. the module `Theorems.Thm_<name>` (dots replaced by underscores).

## `CongruencyTU.NetCCC.claim_37` (6c6d1583-9cfe-5e22-a387-889027d775c0)

Title: Claim 37: circulations of the Lemma 36 network are the bounded solutions of the normalized CCTU problem

```lean
import Mathlib
import Definitions.Def_CongruencyTU_NetworkCCC

open Matrix

namespace CongruencyTU

/-- **Claim 37** (Nägele–Santiago–Zenklusen, *Congruency-Constrained TU Problems Beyond the
Bimodular Case*, arXiv:2109.03148v3 (preprint), pp.25–26, PDF pp.26–27): "There is a solution of the
CCC problem of length no larger than the optimal value of the CCTU problem. Conversely, given a
circulation f for the CCC problem, one can compute in strongly polynomial time a solution x of the
CCTU problem with c⊤x = ℓ(f)."

Let `tree, arc` realize the network matrix `T`, let `b' ≥ 0`, and let `cccOf tree arc b' c γ m r`
be the CCC network of Lemma 36 (arcs `U, Ū, Ē, E`). (i) For every feasible CCC solution `f`, the
vector `x = f|_Ē − f|_E` (`cccToX f`) satisfies `Tx ≤ b'`, `c⊤x = ℓ(f)` and `γ⊤x ≡ r (mod m)`.
(ii) Every `x ∈ ℤⁿ` with `Tx ≤ b'`, `|(Tx)_u| ≤ m − 1` for all rows `u`, `|x_e| ≤ m − 1` for all
columns `e` and `γ⊤x ≡ r (mod m)` is `cccToX f` for a feasible CCC solution `f` with `ℓ(f) = c⊤x`.

**Formalization Note.** The paper states the claim for the normalized problem of Observation 34
(`x ≥ 0`, constraint matrix `[T, −T]`, `b' = b − T x₀`); here `x` is signed and the split
`x = x⁺ − x⁻` is built into the arcs `Ē` (for `x⁺`) and `E` (for `x⁻`). In the forward direction
the paper obtains the bounds `|d⊤x| ≤ m − 1` (rows of `T` and unit vectors) from Theorem 11; here
they are hypotheses, and Theorem 11 is applied where the claim is used (Theorem 35). -/
theorem NetCCC.claim_37 :
    ∀ {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ) (tree : Fin k → Fin (k + 1) × Fin (k + 1))
      (arc : Fin n → Fin (k + 1) × Fin (k + 1)), NetCCC.Realizes T tree arc →
      ∀ (b' : Fin k → ℤ) (c γ : Fin n → ℤ) (m : ℕ) (r : ℤ), 0 ≤ b' →
        (∀ f, (NetCCC.cccOf tree arc b' c γ m r).IsSol f →
          T *ᵥ NetCCC.cccToX f ≤ b' ∧
          c ⬝ᵥ NetCCC.cccToX f = (NetCCC.cccOf tree arc b' c γ m r).len ⬝ᵥ f ∧
          γ ⬝ᵥ NetCCC.cccToX f ≡ r [ZMOD (m : ℤ)]) ∧
        (∀ x : Fin n → ℤ, T *ᵥ x ≤ b' →
          (∀ u, |(T *ᵥ x) u| ≤ ((m - 1 : ℕ) : ℤ)) → (∀ e, |x e| ≤ ((m - 1 : ℕ) : ℤ)) →
          γ ⬝ᵥ x ≡ r [ZMOD (m : ℤ)] →
          ∃ f, (NetCCC.cccOf tree arc b' c γ m r).IsSol f ∧ NetCCC.cccToX f = x ∧
            (NetCCC.cccOf tree arc b' c γ m r).len ⬝ᵥ f = c ⬝ᵥ x) := by sorry

end CongruencyTU
```

## `CongruencyTU.NetCCC.theorem_38` (40154758-ea6c-59a6-887e-c518a23cee41)

Title: Theorem 38 (Camerini–Galbiati–Maffioli): a randomized pseudo-polynomial algorithm for exact length circulations

```lean
import Mathlib
import Definitions.Def_CongruencyTU_Machine
import Definitions.Def_CongruencyTU_NetworkCCC

namespace CongruencyTU

/-- **Theorem 38** ([CGM92]; Nägele–Santiago–Zenklusen, *Congruency-Constrained TU Problems Beyond
the Bimodular Case*, arXiv:2109.03148v3 (preprint), p.27, PDF p.28): "There is a randomized algorithm
for XLC problems in a directed graph G = (V, E) with capacities u : A → ℤ≥0 in time
poly(|V|, max_{a∈A} u(a), max_{a∈A} |ℓ(a)|)." [CGM92] is P. M. Camerini, G. Galbiati, F. Maffioli,
*Random pseudo-polynomial algorithms for exact matroid problems*, J. Algorithms 13 (1992), 258–273
(reduction to exact-cost perfect matching, decided through the coefficients of a random
polynomial determinant).

One program and two polynomials such that on every XLC instance (published
`CongruencyTU.NetworkCCC`, encoding `XLCInst.enc`), with input size `|enc| + |V| + max u + max |ℓ|`:
every run is bounded, an infeasible instance yields `[0]` on every coin string, and a feasible one
yields, with probability at least `1 − 1/|A|`, an answer `1 :: f` with `f` a circulation of length
exactly `L`.

**Formalization Note.** The machine is the published `CongruencyTU.Machine`. "Randomized" is
footnote 4, p.2 (infeasibility always detected, success probability `1 − 1/n`), with `n = |A|`, the
number of flow variables. "Time poly(|V|, max u, max |ℓ|)" is read as polynomial in the size
`|enc| + |V| + max u + max |ℓ|` (`|enc|` accounts for the number of arcs and the target `L`). -/
theorem NetCCC.theorem_38 :
    RandSolves NetCCC.XLCInst.enc (fun Q => Q.enc.length + Q.nv + Q.capNorm + Q.lenNorm)
      (fun _ => True) (fun Q => Q.na) NetCCC.XLCInst.Feasible NetCCC.XLCInst.SolOut := by sorry

end CongruencyTU
```

## `CongruencyTU.NetCCC.lemma_39` (3be42d75-6fc8-5591-a805-b0fad6decbc0)

Title: Lemma 39: CCC with capacities below m reduces to exact length circulation

```lean
import Mathlib
import Definitions.Def_CongruencyTU_Machine
import Definitions.Def_CongruencyTU_NetworkCCC

namespace CongruencyTU

/-- **Lemma 39** (Nägele–Santiago–Zenklusen, *Congruency-Constrained TU Problems Beyond the
Bimodular Case*, arXiv:2109.03148v3 (preprint), p.27, PDF p.28): "A CCC problem in a graph
G = (V, A) with arc lengths ℓ : A → ℤ, capacities u : A → {0, 1, …, m − 1}, and modulus m can be
polynomially reduced to poly(m, |V|, |A|, max_{a∈A} |ℓ(a)|) many XLC problems in G with the same
capacities."

For every modulus `m > 0`: from any randomized XLC algorithm as in Theorem 38 one obtains one
program and two polynomials that solve every CCC instance with modulus `m` and capacities at most
`m − 1` (published `CongruencyTU.NetworkCCC`, encoding `CCCInst.enc`), with input size
`|enc| + |V| + max |ℓ|`: every run is bounded, an infeasible instance yields `[0]` on every coin
string, and a feasible one yields, with probability at least `1 − 1/|A|`, an answer `1 :: f` with
`f` a minimum-length feasible circulation.

**Formalization Note.** "Can be polynomially reduced to … XLC problems" is the algorithmic
statement "an XLC algorithm yields a CCC algorithm", in the machine model of
`CongruencyTU.Machine` and with "randomized" as in footnote 4, p.2 (`n = |A|`). The paper's proof
uses the lengths `ℓ(a)·m²|A| + (η(a) mod m)` and the targets `L·m²|A| + km + r`, `0 ≤ k < m|A|`,
searching for the smallest `L`. The modulus is constant (`∀ m, ∃ program`). -/
theorem NetCCC.lemma_39 :
    ∀ m : ℕ, 0 < m →
      RandSolves NetCCC.XLCInst.enc (fun Q => Q.enc.length + Q.nv + Q.capNorm + Q.lenNorm)
        (fun _ => True) (fun Q => Q.na) NetCCC.XLCInst.Feasible NetCCC.XLCInst.SolOut →
      RandSolves NetCCC.CCCInst.enc (fun Q => Q.enc.length + Q.nv + Q.lenNorm)
        (fun Q => Q.m = m ∧ ∀ a, Q.cap a ≤ m - 1) (fun Q => Q.na)
        NetCCC.CCCInst.Feasible NetCCC.CCCInst.SolOut := by sorry

end CongruencyTU
```

## `CongruencyTU.NetCCC.lemma_36` (94f74008-f4f0-5823-9e63-8c009dff64b1)

Title: Lemma 36 and Observation 34: the program reducing network-matrix CCTU problems to CCC problems

```lean
import Mathlib
import Definitions.Def_CongruencyTU_Machine
import Definitions.Def_CongruencyTU_Instance
import Definitions.Def_CongruencyTU_Network
import Definitions.Def_CongruencyTU_NetworkCCC

namespace CongruencyTU

/-- **Lemma 36** with **Observation 34** (Nägele–Santiago–Zenklusen, *Congruency-Constrained TU
Problems Beyond the Bimodular Case*, arXiv:2109.03148v3 (preprint), pp.23–26, PDF pp.24–27):
"CCTU problems with modulus m, objective vector c, and constraint matrices that are network
matrices can be reduced in strongly polynomial time to CCC problems with modulus m, capacities u
within {0, …, m − 1}, and arc lengths ℓ with ‖ℓ‖∞ ≤ ‖c‖∞." — the reduction program.

For every modulus `m > 0`: from any randomized CCC algorithm as in Lemma 39 one obtains one
program and two polynomials such that on every CCTU instance with modulus `m` and a network
constraint matrix, with input size `|enc| + ‖c‖∞`: every run is bounded, an infeasible instance
yields `[0]` on every coin string, and a feasible one yields, with probability at least `1 − 1/n`,
an answer of the reduction (`NetCCC.ReducedOut`): `[1]` with an integer ray of the relaxation;
or `2 :: (x₀ + x)` with `x₀` an optimal solution of the relaxation and `x = f|_Ē − f|_E` for a
minimizer `f` of the Lemma 36 CCC for `b − T x₀`, `c`, `γ`, `m`, `r − γ⊤x₀` and some realization of
`T`; or `[0]` with that CCC infeasible for some realization of `T` and some solution `x₀` of the
relaxation.

**Formalization Note.** This is the algorithmic part of the reduction: recognizing the network
structure (Lemma 32), solving the relaxation (Observation 34; for an unbounded relaxation the
objective is replaced by `0`), building the CCC instance, calling the CCC algorithm and mapping its
answer back. That such an answer is a correct CCTU answer is Claim 37 together with the proximity
theorem (Theorem 11); it is proved in the reduction of Theorem 35 and is deliberately not part of
this statement. Machine, input size and "randomized" are those of Theorem 35 (`CongruencyTU.Machine`,
footnote 4). -/
theorem NetCCC.lemma_36 :
    ∀ m : ℕ, 0 < m →
      RandSolves NetCCC.CCCInst.enc (fun Q => Q.enc.length + Q.nv + Q.lenNorm)
        (fun Q => Q.m = m ∧ ∀ a, Q.cap a ≤ m - 1) (fun Q => Q.na)
        NetCCC.CCCInst.Feasible NetCCC.CCCInst.SolOut →
      RandSolves OInst.enc (fun P => P.enc.length + P.cNorm)
        (fun P => P.Valid ∧ P.m = m ∧ IsNetworkMatrix P.T) (fun P => P.n)
        (fun P => P.Feasible) NetCCC.ReducedOut := by sorry

end CongruencyTU
```

## `CongruencyTU.Supplement.theorem_11_ii` (4275a9c6-4526-5f2d-b058-9d6e86fb0433)

Title: Theorem 11 (ii), existence: an optimal solution close to every optimal solution of the relaxation

```lean
import Mathlib
import Definitions.Def_CongruencyTU_Instance
import Definitions.Def_CongruencyTU_Appendable
import Definitions.Def_CongruencyTU_Supplement_Opt

open Matrix

namespace CongruencyTU

namespace Supplement

/-- **Theorem 11 (ii), existence** (Nägele–Santiago–Zenklusen, *Congruency-Constrained TU Problems
Beyond the Bimodular Case*, arXiv:2109.03148v3 (preprint), p.7, PDF p.8): "Consider a feasible R-CCTU
problem with modulus m and constraint matrix T. … (ii) For any optimal solution x₀ of the
relaxation, there is an optimal solution x of the R-CCTU problem such that for every vector d that
is TU-appendable to T, we have d⊤(x − x₀) ≤ m − |R| …"

For every feasible R-CCTU problem with totally unimodular `T` and every objective `c`: every
optimal solution `x₀` of the relaxation has an optimal solution `x` of the R-CCTU problem with
`d⊤(x − x₀) ≤ m − |R|` for every `d` TU-appendable to `T`.

**Formalization Note.** This is the first existence clause of (ii) of the published
`CongruencyTU.Supplement.theorem_11`, verbatim with the same binders, without the converse of (ii)
and without the three algorithms. -/
theorem theorem_11_ii :
    ∀ (Q : RInst) (c : Fin Q.n → ℤ), Q.Valid → Q.Feasible →
      ∀ x₀, IsRelOpt Q c x₀ → ∃ x, IsOpt Q c x ∧
        ∀ d, IsTUAppendable Q.T d → d ⬝ᵥ (x - x₀) ≤ (Q.m : ℤ) - Q.R.card := by sorry

end Supplement

end CongruencyTU
```
