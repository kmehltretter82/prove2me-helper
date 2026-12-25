import Definitions.Def_CongruencyTU_Machine
import Definitions.Def_CongruencyTU_Instance
import Definitions.Def_CongruencyTU_Core
import Definitions.Def_CongruencyTU_Network
import Definitions.Def_CongruencyTU_Appendable
import Definitions.Def_CongruencyTU_Pattern
import Theorems.Thm_CongruencyTU_lemma_7
import Theorems.Thm_CongruencyTU_lemma_8
import Theorems.Thm_CongruencyTU_theorem_40
import Theorems.Thm_CongruencyTU_CoreBranch_det_kit
import Theorems.Thm_CongruencyTU_CoreBranch_randomized_part

/-! # Theorem 52 from Theorem 40, Lemmas 7 and 8, and two children

Sketch for `CongruencyTU.theorem_52` (Nägele–Santiago–Zenklusen, arXiv:2109.03148v3, Thm 52).

* Part (i) (randomized, unary objective, `0 < m`) is the child `CoreBranch.randomized_part`.
* Part (ii) (deterministic, `m` a prime power) is proved here from
  - `theorem_40` (branch solver for transposed network matrices),
  - `lemma_7` (conformal decomposition, existence part) and `lemma_8` (compression),
  - the child `CoreBranch.det_kit`. It provides a polynomial-time program that
    1. computes a core split `T = L S + T'` (Lemma 53),
    2. decides the integral ray test,
    3. picks a relaxed point `x00` and a relaxed minimizer `x0`,
    4. runs a given branch solver on candidate lists that cover the boxes of radius `m - 1`
       around `S x00` and `S x0`,
    5. combines the answers.
* Proved here (math level, inlined from `Lean/Proofs/M13_Branch.lean`, `M13_Proximity.lean` and
  `M03_Prox.lean`):
  - the branch instances have exactly the solutions with `S x = σ`;
  - the combination of correct branch answers is correct when the lists dominate;
  - an integral ray plus feasibility gives unboundedness;
  - cost-aware proximity: every solution is dominated by one within `m - 1` of a relaxed
    minimizer on every TU-appendable row. -/

open Matrix
set_option autoImplicit false

namespace CongruencyTU.M13

/-! ## The split `T = L * S + T'` and the branch instances -/

/-- Interface data of a core: `q` interface rows `S`, coefficients `L`, remainder `T'`. -/
structure Split (P : OInst) where
  q : ℕ
  S : Matrix (Fin q) (Fin P.n) ℤ
  L : Matrix (Fin P.k) (Fin q) ℤ
  T' : Matrix (Fin P.k) (Fin P.n) ℤ
  hdec : P.T = L * S + T'

namespace Split

variable {P : OInst} (sp : Split P)

theorem T_mulVec (x : Fin P.n → ℤ) : P.T *ᵥ x = sp.L *ᵥ (sp.S *ᵥ x) + sp.T' *ᵥ x := by
  rw [sp.hdec, Matrix.add_mulVec, Matrix.mulVec_mulVec]

/-- Branch matrix `[S; -S; T']`. It does not depend on `σ`. -/
def brT : Matrix (Fin (sp.q + sp.q + P.k)) (Fin P.n) ℤ :=
  Matrix.of (Fin.append (Fin.append (fun a => sp.S a) (fun a => -sp.S a)) (fun i => sp.T' i))

/-- Branch right-hand side `[σ; -σ; b - Lσ]`. -/
def brB (σ : Fin sp.q → ℤ) : Fin (sp.q + sp.q + P.k) → ℤ :=
  Fin.append (Fin.append σ (-σ)) (P.b - sp.L *ᵥ σ)

/-- The branch instance (reducible so that `(sp.br σ).n` is syntactically `P.n` for `rw`). -/
abbrev br (σ : Fin sp.q → ℤ) : OInst :=
  { k := sp.q + sp.q + P.k, n := P.n, T := sp.brT, b := sp.brB σ, m := P.m, γ := P.γ,
    r := P.r, c := P.c }

theorem brT_top_row (a : Fin sp.q) :
    sp.brT (Fin.castAdd P.k (Fin.castAdd sp.q a)) = sp.S a := by
  funext j; simp [brT]

theorem brT_mid_row (a : Fin sp.q) :
    sp.brT (Fin.castAdd P.k (Fin.natAdd sp.q a)) = -sp.S a := by
  funext j; simp only [brT, Matrix.of_apply, Fin.append_left, Fin.append_right]

theorem brT_bot_row (i : Fin P.k) : sp.brT (Fin.natAdd (sp.q + sp.q) i) = sp.T' i := by
  funext j; simp [brT]

theorem brT_top (x : Fin P.n → ℤ) (a : Fin sp.q) :
    (sp.brT *ᵥ x) (Fin.castAdd P.k (Fin.castAdd sp.q a)) = (sp.S *ᵥ x) a := by
  change sp.brT (Fin.castAdd P.k (Fin.castAdd sp.q a)) ⬝ᵥ x = sp.S a ⬝ᵥ x
  rw [brT_top_row]

theorem brT_mid (x : Fin P.n → ℤ) (a : Fin sp.q) :
    (sp.brT *ᵥ x) (Fin.castAdd P.k (Fin.natAdd sp.q a)) = -(sp.S *ᵥ x) a := by
  change sp.brT (Fin.castAdd P.k (Fin.natAdd sp.q a)) ⬝ᵥ x = -(sp.S a ⬝ᵥ x)
  rw [brT_mid_row, neg_dotProduct]

theorem brT_bot (x : Fin P.n → ℤ) (i : Fin P.k) :
    (sp.brT *ᵥ x) (Fin.natAdd (sp.q + sp.q) i) = (sp.T' *ᵥ x) i := by
  change sp.brT (Fin.natAdd (sp.q + sp.q) i) ⬝ᵥ x = sp.T' i ⬝ᵥ x
  rw [brT_bot_row]

theorem brB_top (σ : Fin sp.q → ℤ) (a : Fin sp.q) :
    sp.brB σ (Fin.castAdd P.k (Fin.castAdd sp.q a)) = σ a := by
  simp [brB]

theorem brB_mid (σ : Fin sp.q → ℤ) (a : Fin sp.q) :
    sp.brB σ (Fin.castAdd P.k (Fin.natAdd sp.q a)) = -σ a := by
  simp only [brB, Fin.append_left, Fin.append_right]; rfl

theorem brB_bot (σ : Fin sp.q → ℤ) (i : Fin P.k) :
    sp.brB σ (Fin.natAdd (sp.q + sp.q) i) = P.b i - (sp.L *ᵥ σ) i := by
  simp [brB]

theorem brT_le_iff (σ : Fin sp.q → ℤ) (x : Fin P.n → ℤ) :
    sp.brT *ᵥ x ≤ sp.brB σ ↔ sp.S *ᵥ x = σ ∧ P.T *ᵥ x ≤ P.b := by
  constructor
  · intro h
    have h1 : ∀ a, (sp.S *ᵥ x) a ≤ σ a := fun a => by
      have := h (Fin.castAdd P.k (Fin.castAdd sp.q a))
      rwa [brT_top, brB_top] at this
    have h2 : ∀ a, σ a ≤ (sp.S *ᵥ x) a := fun a => by
      have := h (Fin.castAdd P.k (Fin.natAdd sp.q a))
      rw [brT_mid, brB_mid] at this
      linarith
    have h3 : ∀ i, (sp.T' *ᵥ x) i ≤ P.b i - (sp.L *ᵥ σ) i := fun i => by
      have := h (Fin.natAdd (sp.q + sp.q) i)
      rwa [brT_bot, brB_bot] at this
    have hS : sp.S *ᵥ x = σ := funext fun a => le_antisymm (h1 a) (h2 a)
    refine ⟨hS, ?_⟩
    intro i
    rw [sp.T_mulVec, hS, Pi.add_apply]
    linarith [h3 i]
  · rintro ⟨hS, hT⟩ i
    refine Fin.addCases (fun j => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun a => ?_) (fun a => ?_) j
      · simp only [brT_top, brB_top, hS, le_refl]
      · simp only [brT_mid, brB_mid, hS, le_refl]
    · rw [brT_bot, brB_bot]
      have := hT i
      rw [sp.T_mulVec, hS, Pi.add_apply] at this
      linarith

/-- The branch solutions are the solutions of `P` on the interface value `σ`. -/
theorem br_isSol (σ : Fin sp.q → ℤ) (x : Fin P.n → ℤ) :
    (sp.br σ).IsSol x ↔ P.IsSol x ∧ sp.S *ᵥ x = σ := by
  show (sp.brT *ᵥ x ≤ sp.brB σ ∧ P.γ ⬝ᵥ x ≡ P.r [ZMOD (P.m : ℤ)]) ↔
    (P.T *ᵥ x ≤ P.b ∧ P.γ ⬝ᵥ x ≡ P.r [ZMOD (P.m : ℤ)]) ∧ sp.S *ᵥ x = σ
  rw [sp.brT_le_iff]
  tauto

/-- Every listed branch dominates: each solution `y` of `P` is matched by a solution of some
listed branch that is at least as good. -/
def Window (L : List (Fin sp.q → ℤ)) : Prop :=
  ∀ y : Fin P.n → ℤ, P.IsSol y →
    ∃ σ ∈ L, ∃ z : Fin P.n → ℤ, (sp.br σ).IsSol z ∧ P.c ⬝ᵥ z ≤ P.c ⬝ᵥ y

end Split

/-! ## Combining the branch answers -/

/-- A vector from a solver output: skip the tag, read entries, default `0` (as `M09A.pv`). -/
def pv (n : ℕ) (o : List ℤ) : Fin n → ℤ := fun j => o.getD (j.val + 1) 0

theorem pv_encVec {n : ℕ} (a : ℤ) (x : Fin n → ℤ) : pv n (a :: encVec x) = x := by
  funext j
  show (a :: List.ofFn x).getD (j.val + 1) 0 = x j
  rw [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_ofFn]
  simp

/-- The best (smallest `c`-value) decoded vector among the outputs tagged `2`. -/
def pickMin (n : ℕ) (c : Fin n → ℤ) : List (List ℤ) → Option (Fin n → ℤ)
  | [] => none
  | o :: os =>
    match pickMin n c os with
    | none => if o.head? = some 2 then some (pv n o) else none
    | some y => if o.head? = some 2 ∧ c ⬝ᵥ pv n o ≤ c ⬝ᵥ y then some (pv n o) else some y

theorem pickMin_none {n : ℕ} (c : Fin n → ℤ) :
    ∀ os : List (List ℤ), pickMin n c os = none → ∀ o ∈ os, o.head? ≠ some 2
  | [], _, o, ho => by simp at ho
  | o :: os, h, o', ho' => by
    cases hp : pickMin n c os with
    | none =>
      simp only [pickMin, hp] at h
      by_cases h2 : o.head? = some 2
      · rw [if_pos h2] at h
        exact absurd h (Option.some_ne_none _)
      · rcases List.mem_cons.mp ho' with rfl | hm
        · exact h2
        · exact pickMin_none c os hp o' hm
    | some y =>
      simp only [pickMin, hp] at h
      by_cases h2 : o.head? = some 2 ∧ c ⬝ᵥ pv n o ≤ c ⬝ᵥ y
      · rw [if_pos h2] at h
        exact absurd h (Option.some_ne_none _)
      · rw [if_neg h2] at h
        exact absurd h (Option.some_ne_none _)

theorem pickMin_some {n : ℕ} (c : Fin n → ℤ) :
    ∀ (os : List (List ℤ)) (x : Fin n → ℤ), pickMin n c os = some x →
      ∃ o ∈ os, o.head? = some 2 ∧ pv n o = x ∧
        ∀ o' ∈ os, o'.head? = some 2 → c ⬝ᵥ x ≤ c ⬝ᵥ pv n o'
  | [], x, h => by simp [pickMin] at h
  | o :: os, x, h => by
    cases hp : pickMin n c os with
    | none =>
      simp only [pickMin, hp] at h
      by_cases h2 : o.head? = some 2
      · rw [if_pos h2] at h
        have hx : pv n o = x := Option.some_injective _ h
        refine ⟨o, List.mem_cons.mpr (Or.inl rfl), h2, hx, ?_⟩
        intro o' ho' h2'
        rcases List.mem_cons.mp ho' with he | hm
        · exact le_of_eq (by rw [he, hx])
        · exact absurd h2' (pickMin_none c os hp o' hm)
      · rw [if_neg h2] at h
        exact absurd h.symm (Option.some_ne_none _)
    | some y =>
      obtain ⟨o0, ho0, h20, hy0, hmin⟩ := pickMin_some c os y hp
      simp only [pickMin, hp] at h
      by_cases h2 : o.head? = some 2 ∧ c ⬝ᵥ pv n o ≤ c ⬝ᵥ y
      · rw [if_pos h2] at h
        have hx : pv n o = x := Option.some_injective _ h
        refine ⟨o, List.mem_cons.mpr (Or.inl rfl), h2.1, hx, ?_⟩
        intro o' ho' h2'
        rcases List.mem_cons.mp ho' with he | hm
        · exact le_of_eq (by rw [he, hx])
        · rw [← hx]
          exact le_trans h2.2 (hmin o' hm h2')
      · rw [if_neg h2] at h
        have hx : y = x := Option.some_injective _ h
        subst hx
        refine ⟨o0, List.mem_cons.mpr (Or.inr ho0), h20, hy0, ?_⟩
        intro o' ho' h2'
        rcases List.mem_cons.mp ho' with he | hm
        · subst he
          have : ¬ c ⬝ᵥ pv n o' ≤ c ⬝ᵥ y := fun hle => h2 ⟨h2', hle⟩
          exact le_of_lt (lt_of_not_ge this)
        · exact hmin o' hm h2'

/-- Combine the branch outputs. -/
def combine (n : ℕ) (c : Fin n → ℤ) (outs : List (List ℤ)) : List ℤ :=
  if [1] ∈ outs then [1] else
    match pickMin n c outs with
    | none => [0]
    | some x => 2 :: encVec x

/-- The branching algorithm on a candidate list `L`, with branch solver `solve`. -/
def alg (P : OInst) (sp : Split P) (L : List (Fin sp.q → ℤ)) (solve : List ℤ → List ℤ) :
    List ℤ :=
  combine P.n P.c (L.map fun σ => solve (sp.br σ).enc)

theorem alg_correct {P : OInst} (sp : Split P) (L : List (Fin sp.q → ℤ))
    (solve : List ℤ → List ℤ) (hW : sp.Window L)
    (hs : ∀ σ ∈ L, (sp.br σ).CorrectOut (solve (sp.br σ).enc)) :
    P.CorrectOut (alg P sp L solve) := by
  unfold alg combine
  by_cases h1 : [1] ∈ L.map (fun σ => solve (sp.br σ).enc)
  · rw [if_pos h1]
    unfold OInst.CorrectOut OInst.SolvedOut
    obtain ⟨σ, hσ, he⟩ := List.mem_map.mp h1
    have hc := hs σ hσ
    unfold OInst.CorrectOut OInst.SolvedOut at hc
    rw [he] at hc
    refine Or.inr (Or.inl ⟨?_, rfl⟩)
    rcases hc with ⟨_, h⟩ | ⟨hU, _⟩ | ⟨x, _, h⟩
    · simp at h
    · intro M
      obtain ⟨x, hx, hlt⟩ := hU M
      exact ⟨x, ((sp.br_isSol σ x).mp hx).1, hlt⟩
    · simp at h
  · rw [if_neg h1]
    split
    next hp =>
      unfold OInst.CorrectOut OInst.SolvedOut
      refine Or.inl ⟨?_, rfl⟩
      rintro ⟨y, hy⟩
      obtain ⟨σ, hσ, z, hz, -⟩ := hW y hy
      have hmemo : solve (sp.br σ).enc ∈ L.map (fun σ => solve (sp.br σ).enc) :=
        List.mem_map.mpr ⟨σ, hσ, rfl⟩
      have h2 := pickMin_none P.c _ hp _ hmemo
      have hc := hs σ hσ
      unfold OInst.CorrectOut OInst.SolvedOut at hc
      rcases hc with ⟨hnf, _⟩ | ⟨_, he⟩ | ⟨x, _, he⟩
      · exact hnf ⟨z, hz⟩
      · exact h1 (by rw [← he]; exact hmemo)
      · exact h2 (by simp [he])
    next x hp =>
      obtain ⟨o, ho, h2, hx, hmin⟩ := pickMin_some P.c _ x hp
      obtain ⟨σ0, hσ0, rfl⟩ := List.mem_map.mp ho
      have hc := hs σ0 hσ0
      unfold OInst.CorrectOut OInst.SolvedOut at hc
      rcases hc with ⟨_, he⟩ | ⟨_, he⟩ | ⟨x0, hmin0, he⟩
      · rw [he] at h2; simp at h2
      · exact (h1 (by rw [← he]; exact ho)).elim
      · have hxx : x = x0 := by rw [← hx, he, pv_encVec]
        subst hxx
        unfold OInst.CorrectOut OInst.SolvedOut
        refine Or.inr (Or.inr ⟨x, ⟨((sp.br_isSol σ0 x).mp hmin0.1).1, ?_⟩, rfl⟩)
        intro y hy
        obtain ⟨σ, hσ, z, hz, hzy⟩ := hW y hy
        have hmemo : solve (sp.br σ).enc ∈ L.map (fun σ => solve (sp.br σ).enc) :=
          List.mem_map.mpr ⟨σ, hσ, rfl⟩
        have hc' := hs σ hσ
        unfold OInst.CorrectOut OInst.SolvedOut at hc'
        rcases hc' with ⟨hnf, _⟩ | ⟨_, he'⟩ | ⟨x1, hmin1, he'⟩
        · exact (hnf ⟨z, hz⟩).elim
        · exact (h1 (by rw [← he']; exact hmemo)).elim
        · have hle := hmin _ hmemo (by simp [he'])
          rw [he', pv_encVec] at hle
          have h3 := hmin1.2 z hz
          exact le_trans hle (le_trans h3 hzy)

/-! ## Unboundedness from an integral ray -/

theorem unbounded_of_ray (P : OInst) (hm : 0 < P.m) {x v : Fin P.n → ℤ} (hx : P.IsSol x)
    (hv : P.T *ᵥ v ≤ 0) (hc : P.c ⬝ᵥ v < 0) : P.Unbounded := by
  intro M
  obtain ⟨s, hs0, hsM⟩ : ∃ s : ℤ, 0 ≤ s ∧ P.c ⬝ᵥ x - M + 1 ≤ s :=
    ⟨max 0 (P.c ⬝ᵥ x - M + 1), le_max_left _ _, le_max_right _ _⟩
  have hm1 : (1 : ℤ) ≤ P.m := by exact_mod_cast hm
  have hsm : 0 ≤ s * (P.m : ℤ) := mul_nonneg hs0 (by linarith)
  refine ⟨x + (s * (P.m : ℤ)) • v, ⟨?_, ?_⟩, ?_⟩
  · intro i
    have h1 := hx.1 i
    have h2 := hv i
    simp only [Pi.zero_apply] at h2
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left h2 hsm]
  · rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have h0 : s * (P.m : ℤ) * (P.γ ⬝ᵥ v) ≡ 0 [ZMOD (P.m : ℤ)] := by
      rw [Int.modEq_zero_iff_dvd]
      exact ⟨s * (P.γ ⬝ᵥ v), by ring⟩
    have h := hx.2.add h0
    rwa [add_zero] at h
  · rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hcv : P.c ⬝ᵥ v ≤ -1 := by omega
    have h1 : s ≤ s * (P.m : ℤ) := by nlinarith
    have h2 : s * (P.m : ℤ) * (P.c ⬝ᵥ v) ≤ -(s * (P.m : ℤ)) := by nlinarith
    linarith

abbrev zeroObj (P : OInst) : OInst := { P with c := 0 }

/-- The same split for the zero-objective instance. -/
abbrev Split.zero {P : OInst} (sp : Split P) : Split (zeroObj P) :=
  ⟨sp.q, sp.S, sp.L, sp.T', sp.hdec⟩


/-! ## Lemma 8 (compression) as used by the proximity argument (from `M03_Prox`) -/

def CompressionSpec : Prop := ∀ (m : ℕ) (_hm : 0 < m) (R : Finset ℕ) (_hR : ∀ r ∈ R, r < m) (ℓ : ℕ)
    (r : Fin ℓ → ℤ) (_hsum : InRes m R (∑ i, r i))
    (_hno : ¬ ∃ i₁ i₂ : Fin ℓ, i₁ ≤ i₂ ∧
      InRes m R (∑ i ∈ Finset.univ.filter (fun i => ¬ (i₁ ≤ i ∧ i ≤ i₂)), r i)),
    ℓ ≤ m - R.card

def DecompositionSpec : Prop := ∀ {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ) (b : Fin k → ℤ)
    (x₀ y : Fin n → ℤ) (_hT : T.IsTotallyUnimodular) (_h₀ : T *ᵥ x₀ ≤ b) (_hy : T *ᵥ y ≤ b),
    ∃ (ys : Fin n → Fin n → ℤ) (lam : Fin n → ℕ),
      y - x₀ = ∑ i, (lam i : ℤ) • ys i ∧
      (∀ i, IsElementary T (ys i)) ∧
      ∀ μ : Fin n → ℕ, (∀ i, μ i ≤ lam i) → T *ᵥ (x₀ + ∑ i, (μ i : ℤ) • ys i) ≤ b

def shiftRes (m : ℕ) (R : Finset ℕ) (c : ℤ) : Finset ℕ :=
  R.image fun r : ℕ => (((r : ℤ) - c) % (m : ℤ)).toNat

theorem shiftRes_lt {m : ℕ} (hm : 0 < m) (R : Finset ℕ) (c : ℤ) :
    ∀ r ∈ shiftRes m R c, r < m := by
  intro r hr
  obtain ⟨r0, -, rfl⟩ := Finset.mem_image.mp hr
  have h1 := Int.emod_nonneg ((r0 : ℤ) - c) (by omega : (m : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos ((r0 : ℤ) - c) (by omega : (0 : ℤ) < m)
  omega

theorem shiftRes_card {m : ℕ} (hm : 0 < m) {R : Finset ℕ} (hR : ∀ r ∈ R, r < m) (c : ℤ) :
    (shiftRes m R c).card = R.card := by
  unfold shiftRes
  refine Finset.card_image_of_injOn fun r1 h1 r2 h2 he => ?_
  have hr1 := hR r1 h1
  have hr2 := hR r2 h2
  have m0 : (0 : ℤ) < m := by omega
  have a1 := Int.emod_nonneg ((r1 : ℤ) - c) m0.ne'
  have a2 := Int.emod_nonneg ((r2 : ℤ) - c) m0.ne'
  have e : ((r1 : ℤ) - c) % m = ((r2 : ℤ) - c) % m := by
    have e := congrArg (fun t : ℕ => (t : ℤ)) he
    simpa only [Int.toNat_of_nonneg a1, Int.toNat_of_nonneg a2] using e
  have h : (r1 : ℤ) - c ≡ (r2 : ℤ) - c [ZMOD m] := e
  have h' : (r1 : ℤ) ≡ (r2 : ℤ) [ZMOD m] := by simpa using h.add_right c
  unfold Int.ModEq at h'
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h'
  exact_mod_cast h'

theorem inRes_shift {m : ℕ} (hm : 0 < m) {R : Finset ℕ} {c z : ℤ} :
    InRes m (shiftRes m R c) z ↔ InRes m R (c + z) := by
  have m0 : (0 : ℤ) < m := by omega
  have cast : ∀ r : ℕ, ((((r : ℤ) - c) % (m : ℤ)).toNat : ℤ) = ((r : ℤ) - c) % m := fun r =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ m0.ne')
  constructor
  · rintro ⟨r', hr', hz⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hr'
    refine ⟨r, hr, ?_⟩
    rw [cast] at hz
    have h2 : z ≡ (r : ℤ) - c [ZMOD m] := hz.trans (Int.mod_modEq _ _)
    have := h2.add_left c
    simpa using this
  · rintro ⟨r, hr, hz⟩
    refine ⟨_, Finset.mem_image_of_mem _ hr, ?_⟩
    rw [cast]
    have h1 : c + z ≡ c + ((r : ℤ) - c) [ZMOD m] := by simpa using hz
    exact (Int.ModEq.add_left_cancel' c h1).trans (Int.mod_modEq _ _).symm

/-! ## Compression (Lemma 8) -/

theorem compress (lemma_8 : CompressionSpec) {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (hm : 0 < m) {R : Finset ℕ}
    (hR : ∀ r ∈ R, r < m) (c : ℤ) (a : ι → ℤ) (lam : ι → ℕ)
    (h : InRes m R (c + ∑ i, (lam i : ℤ) * a i)) :
    ∃ μ : ι → ℕ, (∀ i, μ i ≤ lam i) ∧ ∑ i, μ i ≤ m - R.card ∧
      InRes m R (c + ∑ i, (μ i : ℤ) * a i) := by
  classical
  have ex : ∃ N, ∃ μ : ι → ℕ, (∀ i, μ i ≤ lam i) ∧ ∑ i, μ i = N ∧
      InRes m R (c + ∑ i, (μ i : ℤ) * a i) := ⟨_, lam, fun _ => le_rfl, rfl, h⟩
  obtain ⟨μ, hle, hN, hin⟩ := Nat.find_spec ex
  refine ⟨μ, hle, ?_, hin⟩
  by_contra hbig
  have hcard : Fintype.card (Σ i, Fin (μ i)) = Nat.find ex := by
    rw [Fintype.card_sigma]; simp [hN]
  let e : (Σ i, Fin (μ i)) ≃ Fin (Nat.find ex) := Fintype.equivFinOfCardEq hcard
  let blk : Fin (Nat.find ex) → ι := fun t => (e.symm t).1
  have fib : ∀ i, (Finset.univ.filter (fun t => blk t = i)).card = μ i := fun i => by
    rw [← Fintype.card_subtype]
    rw [Fintype.card_congr ((Equiv.subtypeEquiv e.symm (fun t => Iff.rfl)).trans
      (Equiv.sigmaSubtype i))]
    simp
  have key : ∀ s : Finset (Fin (Nat.find ex)), ∑ t ∈ s, a (blk t) =
      ∑ i, ((s.filter (fun t => blk t = i)).card : ℤ) * a i := by
    intro s
    rw [← Finset.sum_fiberwise s blk (fun t => a (blk t))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2])]
    simp [Finset.sum_const]
  have hsum : InRes m (shiftRes m R c) (∑ t, a (blk t)) := by
    rw [inRes_shift hm]
    have := key Finset.univ
    simp only [fib] at this
    rw [this]; exact hin
  by_cases hex : ∃ i₁ i₂ : Fin (Nat.find ex), i₁ ≤ i₂ ∧ InRes m (shiftRes m R c)
      (∑ t ∈ Finset.univ.filter (fun t => ¬ (i₁ ≤ t ∧ t ≤ i₂)), a (blk t))
  · obtain ⟨i₁, i₂, h12, hres⟩ := hex
    set s := Finset.univ.filter (fun t : Fin (Nat.find ex) => ¬ (i₁ ≤ t ∧ t ≤ i₂)) with hs
    let μ' : ι → ℕ := fun i => (s.filter (fun t => blk t = i)).card
    have hμ' : ∀ i, μ' i ≤ lam i := fun i =>
      le_trans (by
        rw [← fib i]
        exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ s)))
        (hle i)
    have hsumμ' : ∑ i, μ' i = s.card :=
      (Finset.card_eq_sum_card_fiberwise (fun t _ => Finset.mem_univ (blk t))).symm
    have hslt : s.card < Nat.find ex := by
      have hss : s ⊂ Finset.univ := (Finset.ssubset_iff_of_subset (Finset.subset_univ s)).mpr
        ⟨i₁, Finset.mem_univ _, by simp [hs, h12]⟩
      simpa using Finset.card_lt_card hss
    have hin' : InRes m R (c + ∑ i, (μ' i : ℤ) * a i) := by
      rw [← inRes_shift hm, ← key s]; exact hres
    exact Nat.find_min ex (show ∑ i, μ' i < Nat.find ex by rw [hsumμ']; exact hslt)
      ⟨μ', hμ', rfl, hin'⟩
  · have := lemma_8 m hm (shiftRes m R c) (shiftRes_lt hm R c) _ (fun t => a (blk t)) hsum hex
    rw [shiftRes_card hm hR c] at this
    omega

/-! ## Proximity with cost control (Lemmas 7 and 8, `R = {r mod m}`) -/

theorem inRes_single {m : ℕ} (hm : 0 < m) (r z : ℤ) :
    InRes m {(r % (m : ℤ)).toNat} z ↔ z ≡ r [ZMOD (m : ℤ)] := by
  have cast : (((r % (m : ℤ)).toNat : ℕ) : ℤ) = r % (m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : (m : ℤ) ≠ 0))
  constructor
  · rintro ⟨r', hr', hz⟩
    rw [Finset.mem_singleton] at hr'
    subst hr'
    rw [cast] at hz
    exact hz.trans (Int.mod_modEq _ _)
  · intro h
    refine ⟨_, Finset.mem_singleton_self _, ?_⟩
    rw [cast]
    exact h.trans (Int.mod_modEq _ _).symm

/-- `M03.proximity` (Lean/Proofs/M03_Prox.lean) around a relaxed minimizer `x₀`, with one residue: the compressed point is
feasible, at least as good as `y`, and within `m − 1` of `x₀` on every appendable row. -/
theorem cost_proximity (h8 : CompressionSpec) (h7 : DecompositionSpec)
    {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ) (b : Fin k → ℤ) (hT : T.IsTotallyUnimodular)
    {m : ℕ} (hm : 0 < m) (γ c : Fin n → ℤ) (r : ℤ) (x0 y : Fin n → ℤ) (h0 : T *ᵥ x0 ≤ b)
    (hmin : ∀ x, T *ᵥ x ≤ b → c ⬝ᵥ x0 ≤ c ⬝ᵥ x) (hy : T *ᵥ y ≤ b)
    (hyc : γ ⬝ᵥ y ≡ r [ZMOD (m : ℤ)]) :
    ∃ z, T *ᵥ z ≤ b ∧ γ ⬝ᵥ z ≡ r [ZMOD (m : ℤ)] ∧ c ⬝ᵥ z ≤ c ⬝ᵥ y ∧
      ∀ d, IsTUAppendable T d → |d ⬝ᵥ z - d ⬝ᵥ x0| ≤ ((m - 1 : ℕ) : ℤ) := by
  obtain ⟨ys, lam, hdec, hel, hrec⟩ := h7 T b x0 y hT h0 hy
  have hyeq : y = x0 + ∑ i, (lam i : ℤ) • ys i := by rw [← hdec]; abel
  have dot : ∀ (v : Fin n → ℤ) (μ : Fin n → ℕ), v ⬝ᵥ (x0 + ∑ i, (μ i : ℤ) • ys i) =
      v ⬝ᵥ x0 + ∑ i, (μ i : ℤ) * (v ⬝ᵥ ys i) := fun v μ => by
    rw [dotProduct_add, dotProduct_sum]; simp only [dotProduct_smul, smul_eq_mul]
  have hR : ∀ r' ∈ ({(r % (m : ℤ)).toNat} : Finset ℕ), r' < m := by
    intro r' hr'
    rw [Finset.mem_singleton] at hr'
    subst hr'
    have h1 := Int.emod_nonneg r (by omega : (m : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos r (by omega : (0 : ℤ) < m)
    omega
  have hyc' : InRes m {(r % (m : ℤ)).toNat} (γ ⬝ᵥ y) := (inRes_single hm r _).mpr hyc
  rw [hyeq, dot γ lam] at hyc'
  obtain ⟨μ, hμ, hsum, hin⟩ := compress h8 hm hR (γ ⬝ᵥ x0) (fun i => γ ⬝ᵥ ys i) lam hyc'
  rw [Finset.card_singleton] at hsum
  -- every used step has nonnegative cost, since `x₀` minimizes `c` over the relaxation
  have hstep : ∀ i, lam i ≠ 0 → 0 ≤ c ⬝ᵥ ys i := by
    intro i hi
    have hle : ∀ j, (Pi.single i 1 : Fin n → ℕ) j ≤ lam j := fun j => by
      by_cases hj : j = i
      · rw [hj, Pi.single_eq_same]; omega
      · rw [Pi.single_eq_of_ne hj]; exact Nat.zero_le _
    have hs : ∑ j, (((Pi.single i 1 : Fin n → ℕ) j : ℕ) : ℤ) • ys j = ys i := by
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp)
        (fun h => absurd (Finset.mem_univ i) h)]
      simp
    have hfe : T *ᵥ (x0 + ys i) ≤ b := by
      have e : x0 + ys i = x0 + ∑ j, (((Pi.single i 1 : Fin n → ℕ) j : ℕ) : ℤ) • ys j := by
        rw [hs]
      rw [e]
      exact hrec _ hle
    have h := hmin _ hfe
    rw [dotProduct_add] at h
    linarith
  have hcost : c ⬝ᵥ (x0 + ∑ i, (μ i : ℤ) • ys i) ≤ c ⬝ᵥ y := by
    rw [dot c μ, hyeq, dot c lam]
    have hsum_le : ∑ i, (μ i : ℤ) * (c ⬝ᵥ ys i) ≤ ∑ i, (lam i : ℤ) * (c ⬝ᵥ ys i) :=
      Finset.sum_le_sum fun i _ => by
        by_cases hl : lam i = 0
        · have hμ0 : μ i = 0 := by have := hμ i; omega
          simp [hμ0, hl]
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hμ i) (hstep i hl)
    linarith
  refine ⟨x0 + ∑ i, (μ i : ℤ) • ys i, hrec μ hμ, ?_, hcost, fun d hd => ?_⟩
  · apply (inRes_single hm r _).mp
    rw [dot γ μ]
    exact hin
  · rw [dot d μ, add_sub_cancel_left]
    have hunit : ∀ i, -1 ≤ d ⬝ᵥ ys i ∧ d ⬝ᵥ ys i ≤ 1 := fun i => by
      rcases hel i d hd with h | h | h <;> omega
    have hc : (∑ i, (μ i : ℤ)) ≤ ((m - 1 : ℕ) : ℤ) := by exact_mod_cast hsum
    have hu : ∑ i, (μ i : ℤ) * (d ⬝ᵥ ys i) ≤ ∑ i, (μ i : ℤ) :=
      Finset.sum_le_sum fun i _ => by
        have := hunit i
        have h0 : (0 : ℤ) ≤ μ i := Nat.cast_nonneg _
        nlinarith
    have hl : -∑ i, (μ i : ℤ) ≤ ∑ i, (μ i : ℤ) * (d ⬝ᵥ ys i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun i _ => by
        have := hunit i
        have h0 : (0 : ℤ) ≤ μ i := Nat.cast_nonneg _
        nlinarith
    rw [abs_le]; constructor <;> linarith

/-! ## Lemmas 7 and 8 from the platform (proved theorems) -/

/-- Lemma 8 (canonical, proved) is literally `CompressionSpec`. -/
theorem h8_of_lemma_8 : CompressionSpec := lemma_8

/-- The existence part of Lemma 7 (canonical, proved; the RAM part is dropped). -/
theorem h7_of_lemma_7 : DecompositionSpec := by
  obtain ⟨Pr, p, q, h⟩ := lemma_7
  intro k n T b x₀ y hT h₀ hy
  obtain ⟨_, ys, lam, _, h1, h2, h3⟩ := h T b x₀ y hT h₀ hy
  exact ⟨ys, lam, h1, h2, h3⟩

/-! ## The combination step in the fold form of the child `CoreBranch.det_kit` -/

/-- `pickMin` as a right fold. -/
theorem pickMin_eq_foldr (n : ℕ) (c : Fin n → ℤ) (os : List (List ℤ)) :
    pickMin n c os = List.foldr (fun (o : List ℤ) (acc : Option (Fin n → ℤ)) =>
      acc.elim (if o.head? = some 2 then some (pv n o) else none)
        (fun y => if o.head? = some 2 ∧ c ⬝ᵥ pv n o ≤ c ⬝ᵥ y then some (pv n o) else some y))
      none os := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    rw [List.foldr_cons, ← ih]
    cases h : pickMin n c os with
    | none => first | (simp only [pickMin, h, Option.elim_none]; done) | simp [pickMin, h]
    | some y => first | (simp only [pickMin, h, Option.elim_some]; done) | simp [pickMin, h]

/-- The combination step exactly as written in the child statement (up to unfolding `pv`). -/
def combineF (n : ℕ) (c : Fin n → ℤ) (outs : List (List ℤ)) : List ℤ :=
  if [1] ∈ outs then [1] else
    (List.foldr (fun (o : List ℤ) (acc : Option (Fin n → ℤ)) =>
      acc.elim (if o.head? = some 2 then some (pv n o) else none)
        (fun y => if o.head? = some 2 ∧ c ⬝ᵥ pv n o ≤ c ⬝ᵥ y then some (pv n o) else some y))
      none outs).elim [0] (fun x => 2 :: encVec x)

theorem combineF_eq (n : ℕ) (c : Fin n → ℤ) (outs : List (List ℤ)) :
    combineF n c outs = combine n c outs := by
  unfold combineF combine
  rw [← pickMin_eq_foldr n c outs]
  cases h : pickMin n c outs <;> first | rfl | simp

/-! ## Correctness of the two-phase algorithm with explicit candidate lists -/

theorem alg52F_correct (h8 : CompressionSpec) (h7 : DecompositionSpec)
    (P : OInst) (hV : P.Valid) {m : ℕ} (hPm : P.m = m) (sp : Split P)
    (hAp : ∀ a, IsTUAppendable P.T (sp.S a))
    (hTU : sp.brT.IsTotallyUnimodular) (hnet : IsNetworkMatrix sp.brT.transpose)
    (solve : List ℤ → List ℤ)
    (hsolve : ∀ Q : OInst, Q.Valid → Q.m = m → IsNetworkMatrix Q.T.transpose →
      Q.CorrectOut (solve Q.enc))
    (ray : Bool) (hray : ray = true ↔ ∃ v : Fin P.n → ℤ, P.T *ᵥ v ≤ 0 ∧ P.c ⬝ᵥ v < 0)
    (x0 x00 : Fin P.n → ℤ) (L0 L1 : List (Fin sp.q → ℤ))
    (h00 : (∃ y : Fin P.n → ℤ, P.T *ᵥ y ≤ P.b) → P.T *ᵥ x00 ≤ P.b)
    (h0 : ray = false → (∃ y : Fin P.n → ℤ, P.T *ᵥ y ≤ P.b) →
      P.T *ᵥ x0 ≤ P.b ∧ ∀ y : Fin P.n → ℤ, P.T *ᵥ y ≤ P.b → P.c ⬝ᵥ x0 ≤ P.c ⬝ᵥ y)
    (hL0 : ∀ σ : Fin sp.q → ℤ,
      (∀ a, |σ a - (sp.S *ᵥ x00) a| ≤ ((m - 1 : ℕ) : ℤ)) → σ ∈ L0)
    (hL1 : ∀ σ : Fin sp.q → ℤ,
      (∀ a, |σ a - (sp.S *ᵥ x0) a| ≤ ((m - 1 : ℕ) : ℤ)) → σ ∈ L1) :
    P.CorrectOut
      (if combineF P.n 0 (L0.map fun σ => solve (sp.zero.br σ).enc) = [0] then [0]
        else if ray then [1] else combineF P.n P.c (L1.map fun σ => solve (sp.br σ).enc)) := by
  subst hPm
  rw [combineF_eq, combineF_eq]
  show P.CorrectOut (if alg (zeroObj P) sp.zero L0 solve = [0] then [0]
    else if ray then [1] else alg P sp L1 solve)
  -- phase 1: zero objective, candidates around the relaxed point `x00`
  have hW0 : sp.zero.Window L0 := by
    intro y hy
    obtain ⟨z, hz, hzc, hzcost, hzd⟩ := cost_proximity h8 h7 P.T P.b hV.1 hV.2 P.γ 0 P.r
      x00 y (h00 ⟨y, hy.1⟩) (fun x _ => by simp) hy.1 hy.2
    exact ⟨sp.S *ᵥ z, hL0 _ (fun a => hzd (sp.S a) (hAp a)), z,
      (sp.zero.br_isSol _ z).mpr ⟨⟨hz, hzc⟩, rfl⟩, hzcost⟩
  have hc0 : (zeroObj P).CorrectOut (alg (zeroObj P) sp.zero L0 solve) :=
    alg_correct sp.zero L0 solve hW0 (fun σ _ => hsolve _ ⟨hTU, hV.2⟩ rfl hnet)
  unfold OInst.CorrectOut OInst.SolvedOut at hc0
  have hinf : alg (zeroObj P) sp.zero L0 solve = [0] → ¬ P.Feasible := by
    intro h0'
    rcases hc0 with ⟨h, _⟩ | ⟨_, he⟩ | ⟨x, _, he⟩
    · exact h
    · rw [h0'] at he; simp at he
    · rw [h0'] at he; simp at he
  have hfeas : alg (zeroObj P) sp.zero L0 solve ≠ [0] → P.Feasible := by
    intro h0'
    rcases hc0 with ⟨_, he⟩ | ⟨hU, _⟩ | ⟨x, hmin, _⟩
    · exact (h0' he).elim
    · obtain ⟨x, hx, _⟩ := hU 0
      exact ⟨x, hx⟩
    · exact ⟨x, hmin.1⟩
  by_cases h0' : alg (zeroObj P) sp.zero L0 solve = [0]
  · rw [if_pos h0']
    exact Or.inl ⟨hinf h0', rfl⟩
  rw [if_neg h0']
  obtain ⟨xf, hxf⟩ := hfeas h0'
  by_cases hr : ∃ v : Fin P.n → ℤ, P.T *ᵥ v ≤ 0 ∧ P.c ⬝ᵥ v < 0
  · rw [if_pos (hray.mpr hr)]
    obtain ⟨v, hv, hcv⟩ := hr
    exact Or.inr (Or.inl ⟨unbounded_of_ray P hV.2 hxf hv hcv, rfl⟩)
  -- phase 2: no ray, candidates around the relaxed minimizer `x0`
  have hnr : ¬ ray = true := fun h => hr (hray.mp h)
  rw [if_neg hnr]
  obtain ⟨hx0, hmin⟩ := h0 (Bool.eq_false_iff.mpr hnr) ⟨xf, hxf.1⟩
  have hW : sp.Window L1 := by
    intro y hy
    obtain ⟨z, hz, hzc, hzcost, hzd⟩ := cost_proximity h8 h7 P.T P.b hV.1 hV.2 P.γ P.c P.r
      x0 y hx0 hmin hy.1 hy.2
    exact ⟨sp.S *ᵥ z, hL1 _ (fun a => hzd (sp.S a) (hAp a)), z,
      (sp.br_isSol _ z).mpr ⟨⟨hz, hzc⟩, rfl⟩, hzcost⟩
  exact alg_correct sp L1 solve hW (fun σ _ => hsolve _ ⟨hTU, hV.2⟩ rfl hnet)

/-! ## Part (ii) of Theorem 52 -/

theorem part_ii (s m : ℕ) : IsPrimePow m →
    DetSolves OInst.enc (fun P => P.enc.length)
      (fun P => P.Valid ∧ P.m = m ∧ HasCoreOfSize P.T s) OInst.CorrectOut := by
  intro hm
  obtain ⟨B, pB, qB, hB⟩ := theorem_40 m hm
  obtain ⟨A, p, q, hA⟩ := CoreBranch.det_kit s m B pB qB
    (fun Q hQ hQm hQn => (hB Q ⟨hQ, hQm, hQn⟩).1)
  refine ⟨A, p, q, fun P hP => ?_⟩
  obtain ⟨hV, hPm, hcore⟩ := hP
  obtain ⟨hrun, t, S, L, T', _, hdec, hAp, hTU, hnet, ray, x0, x00, L0, L1,
    hray, h00, h0, hL0, hL1, hout⟩ := hA P hV hPm hcore
  refine ⟨hrun, ?_⟩
  show P.CorrectOut (outputAfter A noOracle noCoins P.enc (p.eval P.enc.length))
  rw [hout]
  exact alg52F_correct h8_of_lemma_8 h7_of_lemma_7 P hV hPm ⟨t, S, L, T', hdec⟩ hAp hTU hnet
    (fun I => outputAfter B noOracle noCoins I (pB.eval I.length))
    (fun Q hQ hQm hQn => (hB Q ⟨hQ, hQm, hQn⟩).2) ray hray x0 x00 L0 L1 h00 h0 hL0 hL1

end CongruencyTU.M13

open CongruencyTU

theorem solution :
    ∀ s m : ℕ,
      (0 < m →
        RandSolves OInst.enc (fun P => P.enc.length + P.cNorm)
          (fun P => P.Valid ∧ P.m = m ∧ HasCoreOfSize P.T s) (fun P => P.n)
          (fun P => P.Feasible) OInst.SolvedOut) ∧
      (IsPrimePow m →
        DetSolves OInst.enc (fun P => P.enc.length)
          (fun P => P.Valid ∧ P.m = m ∧ HasCoreOfSize P.T s) OInst.CorrectOut) :=
  fun s m => ⟨CoreBranch.randomized_part s m, CongruencyTU.M13.part_ii s m⟩
