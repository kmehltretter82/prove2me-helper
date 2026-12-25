import Mathlib
import Definitions.Def_CongruencyTU_Instance
import Definitions.Def_CongruencyTU_Network

open Matrix

namespace CongruencyTU

namespace NetCCC

/-! # Circulation problems behind Theorem 35 (network matrices)

Nägele–Santiago–Zenklusen, *Congruency-Constrained TU Problems Beyond the Bimodular Case*,
arXiv:2109.03148v3 (preprint), Section 4.1, pp.24–27 (PDF pp.25–28).

* **Circulation** (p.24): in a digraph `G = (V, A)` with capacities `u : A → ℤ≥0`, a map
  `f : A → ℤ≥0` with `f(a) ≤ u(a)` for every arc and `f(δ⁺(v)) = f(δ⁻(v))` for every vertex. Its
  length for arc lengths `ℓ : A → ℤ` is `ℓ(f) = Σ ℓ(a) f(a)`.
* **CCC** (Congruency-Constrained Circulation, p.24): given `u, ℓ, η : A → ℤ, r ∈ ℤ, m ∈ ℤ>0`, find a
  minimum-length circulation `f` with `Σ η(a) f(a) ≡ r (mod m)`.
* **XLC** (Exact Length Circulation, p.27): given `u, ℓ` and `L ∈ ℤ`, find a circulation with
  `ℓ(f) = L`.
* **The CCC of Lemma 36** (p.25): for a network matrix `T` with tree `(V, U)` (rows) and digraph
  `(V, E)` (columns), the graph with arc set `U ∪ Ū ∪ Ē` (bars are reversed arcs), capacities
  `min{b_a, m − 1}` on `U` and `m − 1` on `Ū ∪ Ē`, lengths `c` and congruency weights `γ` on `Ē`,
  and `0` on `U ∪ Ū`.

**Formalization Note.**
* Vertices are `Fin nv`, arcs `Fin na`; arc `a` goes from `(arc a).1` to `(arc a).2`; parallel arcs
  and loops are allowed. Capacities are natural numbers, flows are integer vectors `Fin na → ℤ`
  with `0 ≤ f ≤ u` (so integral circulations, as in the paper).
* Encodings: a network is listed as the arcs (tail, head), then the capacities, then the lengths;
  a CCC instance as `[nv, na, m, r] ++ network ++ η`, an XLC instance as `[nv, na, L] ++ network`.
  Answers: `[0]` (infeasible), `1 :: f` (a solution).
* The paper applies Lemma 36 to the *normalized* problem of Observation 34 (p.23): it shifts `x` by
  an optimal solution `x₀` of the relaxation, which turns `b` into `b − T x₀` and `r` into
  `r − γ⊤x₀`, and splits `x = x⁺ − x⁻`, which replaces `T` by `[T, −T]`. A column `−T_e` is the
  network column of the reversed arc of `e`, whose reverse is `e` itself. So `cccOf` below is the
  Lemma 36 network of the normalized problem: arcs `U`, `Ū`, `Ē` (for `x⁺`) and `E` (for `x⁻`, length
  `−c`, weight `−γ`), and `cccToX f = f|_Ē − f|_E` is the map back to `x` (p.26).
* `ReducedOut` is the answer of the reduction program of Lemma 36 / Observation 34, described in
  terms of the CCC instance it builds (realization of `T`, optimum `x₀` of the relaxation, minimizer
  `f` of the CCC); it is used to split the algorithmic part of Theorem 35 from its proof of
  correctness (Claim 37 and the proximity theorem, Theorem 11). -/

/-- A digraph on `Fin nv` with arcs `Fin na`, capacities and arc lengths. -/
structure CircNet where
  nv : ℕ
  na : ℕ
  arc : Fin na → Fin nv × Fin nv
  cap : Fin na → ℕ
  len : Fin na → ℤ

namespace CircNet

/-- `f` is an (integral) circulation: `0 ≤ f ≤ u` and in-flow equals out-flow at every vertex. -/
def IsCirc (G : CircNet) (f : Fin G.na → ℤ) : Prop :=
  (∀ a, 0 ≤ f a ∧ f a ≤ (G.cap a : ℤ)) ∧
  ∀ v : Fin G.nv, ∑ a ∈ Finset.univ.filter (fun a => (G.arc a).1 = v), f a =
    ∑ a ∈ Finset.univ.filter (fun a => (G.arc a).2 = v), f a

/-- The list `tail₁, head₁, …, tail_na, head_na, u₁, …, u_na, ℓ₁, …, ℓ_na`. -/
def encNet (G : CircNet) : List ℤ :=
  (List.ofFn fun a => [(((G.arc a).1 : ℕ) : ℤ), (((G.arc a).2 : ℕ) : ℤ)]).flatten ++
    List.ofFn (fun a => (G.cap a : ℤ)) ++ encVec G.len

/-- `max_a u(a)`. -/
def capNorm (G : CircNet) : ℕ := Finset.univ.sup G.cap

/-- `max_a |ℓ(a)|`. -/
def lenNorm (G : CircNet) : ℕ := Finset.univ.sup fun a => (G.len a).natAbs

end CircNet

/-- **CCC instance** (p.24): a network with congruency weights `η`, modulus `m` and residue `r`. -/
structure CCCInst extends CircNet where
  η : Fin na → ℤ
  m : ℕ
  r : ℤ

namespace CCCInst

/-- A feasible solution: a circulation with `η⊤f ≡ r (mod m)`. -/
def IsSol (Q : CCCInst) (f : Fin Q.na → ℤ) : Prop :=
  Q.IsCirc f ∧ Q.η ⬝ᵥ f ≡ Q.r [ZMOD (Q.m : ℤ)]

/-- The CCC problem is feasible. -/
def Feasible (Q : CCCInst) : Prop := ∃ f, Q.IsSol f

/-- A minimum-length feasible solution. -/
def IsMin (Q : CCCInst) (f : Fin Q.na → ℤ) : Prop :=
  Q.IsSol f ∧ ∀ g, Q.IsSol g → Q.len ⬝ᵥ f ≤ Q.len ⬝ᵥ g

/-- Encoding `[nv, na, m, r] ++ network ++ η`. -/
def enc (Q : CCCInst) : List ℤ :=
  [(Q.nv : ℤ), (Q.na : ℤ), (Q.m : ℤ), Q.r] ++ Q.encNet ++ encVec Q.η

/-- A correct answer of a feasible CCC problem: `1 :: f` with `f` a minimizer. -/
def SolOut (Q : CCCInst) (out : List ℤ) : Prop := ∃ f, Q.IsMin f ∧ out = 1 :: encVec f

end CCCInst

/-- **XLC instance** (p.27): a network with a target length `L`. -/
structure XLCInst extends CircNet where
  L : ℤ

namespace XLCInst

/-- A feasible solution: a circulation of length exactly `L`. -/
def IsSol (Q : XLCInst) (f : Fin Q.na → ℤ) : Prop := Q.IsCirc f ∧ Q.len ⬝ᵥ f = Q.L

/-- The XLC problem is feasible. -/
def Feasible (Q : XLCInst) : Prop := ∃ f, Q.IsSol f

/-- Encoding `[nv, na, L] ++ network`. -/
def enc (Q : XLCInst) : List ℤ := [(Q.nv : ℤ), (Q.na : ℤ), Q.L] ++ Q.encNet

/-- A correct answer of a feasible XLC problem: `1 :: f` with `f` a solution. -/
def SolOut (Q : XLCInst) (out : List ℤ) : Prop := ∃ f, Q.IsSol f ∧ out = 1 :: encVec f

end XLCInst

/-- `tree` and `arc` realize `T` as a network matrix (Definition 31, as in `IsNetworkMatrix`). -/
def Realizes {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ) (tree : Fin k → Fin (k + 1) × Fin (k + 1))
    (arc : Fin n → Fin (k + 1) × Fin (k + 1)) : Prop :=
  (treeGraph tree).IsTree ∧ (∀ u, (tree u).1 ≠ (tree u).2) ∧
    Function.Injective (fun u => s((tree u).1, (tree u).2)) ∧
    ∀ u a, T u a = pathSign (treeGraph tree) (tree u) (arc a).1 (arc a).2

/-- **The CCC of Lemma 36** (p.25) for the normalized problem with right-hand side `b'`, objective
`c`, weights `γ`, modulus `m`, residue `r`. Arcs: `U` (indices `0 … k−1`, capacity
`min{b'_u, m − 1}`), `Ū` (reversed tree arcs, capacity `m − 1`), `Ē` (reversed column arcs, capacity
`m − 1`, length `c`, weight `γ`), `E` (column arcs, capacity `m − 1`, length `−c`, weight `−γ`). -/
def cccOf {k n : ℕ} (tree : Fin k → Fin (k + 1) × Fin (k + 1))
    (arc : Fin n → Fin (k + 1) × Fin (k + 1)) (b' : Fin k → ℤ) (c γ : Fin n → ℤ) (m : ℕ)
    (r : ℤ) : CCCInst where
  nv := k + 1
  na := k + k + n + n
  arc := Fin.append (Fin.append (Fin.append tree (fun u => ((tree u).2, (tree u).1)))
    (fun e => ((arc e).2, (arc e).1))) arc
  cap := Fin.append (Fin.append (Fin.append (fun u => min (b' u).toNat (m - 1)) (fun _ => m - 1))
    (fun _ => m - 1)) (fun _ => m - 1)
  len := Fin.append (Fin.append (Fin.append (fun _ => 0) (fun _ => 0)) c) (fun e => -c e)
  η := Fin.append (Fin.append (Fin.append (fun _ => 0) (fun _ => 0)) γ) (fun e => -γ e)
  m := m
  r := r

/-- The map back from a circulation of `cccOf` to `x` (p.26): `x(e) = f(ē) − f(e)`. -/
def cccToX {k n : ℕ} (f : Fin (k + k + n + n) → ℤ) : Fin n → ℤ :=
  fun e => f (Fin.castAdd n (Fin.natAdd (k + k) e)) - f (Fin.natAdd (k + k + n) e)

/-- The relaxation `min {c⊤x : Tx ≤ b, x ∈ ℤⁿ}` is unbounded along an integer ray. -/
def HasRay (P : OInst) : Prop := ∃ v : Fin P.n → ℤ, P.T *ᵥ v ≤ 0 ∧ P.c ⬝ᵥ v < 0

/-- `x` is an optimal solution of the relaxation `min {c⊤x : Tx ≤ b, x ∈ ℤⁿ}`. -/
def RelOpt (P : OInst) (x : Fin P.n → ℤ) : Prop :=
  P.T *ᵥ x ≤ P.b ∧ ∀ y, P.T *ᵥ y ≤ P.b → P.c ⬝ᵥ x ≤ P.c ⬝ᵥ y

/-- **The answer of the reduction program of Lemma 36**, in terms of the CCC instance it builds.
One of:
1. `[1]`, and the relaxation is unbounded along an integer ray;
2. `2 :: (x₀ + cccToX f)`, where `tree, arc` realize `T`, `x₀` is an optimal solution of the
   relaxation and `f` is a minimizer of the CCC of Lemma 36 for `b − T x₀`, `c`, `γ`, `m`,
   `r − γ⊤x₀`;
3. `[0]`, where `tree, arc` realize `T`, `x₀` solves the relaxation and that CCC is infeasible. -/
def ReducedOut (P : OInst) (out : List ℤ) : Prop :=
  (HasRay P ∧ out = [1]) ∨
  (∃ (tree : Fin P.k → Fin (P.k + 1) × Fin (P.k + 1)) (arc : Fin P.n → Fin (P.k + 1) × Fin (P.k + 1)),
    Realizes P.T tree arc ∧ ∃ x₀, RelOpt P x₀ ∧
      ∃ f, (cccOf tree arc (P.b - P.T *ᵥ x₀) P.c P.γ P.m (P.r - P.γ ⬝ᵥ x₀)).IsMin f ∧
        out = 2 :: encVec (x₀ + cccToX f)) ∨
  (out = [0] ∧
    ∃ (tree : Fin P.k → Fin (P.k + 1) × Fin (P.k + 1)) (arc : Fin P.n → Fin (P.k + 1) × Fin (P.k + 1)),
      Realizes P.T tree arc ∧ ∃ x₀, P.T *ᵥ x₀ ≤ P.b ∧
        ¬ (cccOf tree arc (P.b - P.T *ᵥ x₀) P.c P.γ P.m (P.r - P.γ ⬝ᵥ x₀)).Feasible)

end NetCCC

end CongruencyTU
