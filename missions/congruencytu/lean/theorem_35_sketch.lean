import Mathlib
import Definitions.Def_CongruencyTU_Machine
import Definitions.Def_CongruencyTU_Instance
import Definitions.Def_CongruencyTU_Network
import Definitions.Def_CongruencyTU_Appendable
import Definitions.Def_CongruencyTU_Supplement_Opt
import Definitions.Def_CongruencyTU_NetworkCCC
import Theorems.Thm_CongruencyTU_NetCCC_claim_37
import Theorems.Thm_CongruencyTU_NetCCC_theorem_38
import Theorems.Thm_CongruencyTU_NetCCC_lemma_39
import Theorems.Thm_CongruencyTU_NetCCC_lemma_36
import Theorems.Thm_CongruencyTU_Supplement_theorem_11_ii

/-! Sketch for Theorem 35 (Nägele–Santiago–Zenklusen, arXiv:2109.03148v3, p.24–27).

Theorem 35 ⇐ Lemma 36 (the reduction program, `NetCCC.lemma_36`) ∘ Lemma 39
(`NetCCC.lemma_39`) ∘ Theorem 38 [CGM92] (`NetCCC.theorem_38`), with the correctness of the
reduction proved here from Claim 37 (`NetCCC.claim_37`, proved) and the proximity theorem,
Theorem 11 (ii) (`Supplement.theorem_11_ii`). -/

open Matrix

namespace CongruencyTU.SK35

open CongruencyTU

open Classical in
/-- `RandSolves` is monotone in the answer predicate (on feasible inputs of the domain). -/
theorem randSolves_mono {α : Type*} {enc : α → List ℤ} {size : α → ℕ} {Dom : α → Prop}
    {nv : α → ℕ} {F : α → Prop} {G G' : α → List ℤ → Prop}
    (h : RandSolves enc size Dom nv F G) (hG : ∀ a, Dom a → F a → ∀ out, G a out → G' a out) :
    RandSolves enc size Dom nv F G' := by
  obtain ⟨P, p, q, hP⟩ := h
  refine ⟨P, p, q, fun a ha => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hP a ha
  refine ⟨h1, h2, fun hF => (h3 hF).trans ?_⟩
  have hsub : (Finset.univ.filter fun c : Fin (p.eval (size a)) → Bool =>
        G a (outputAfter P noOracle (extendCoins c) (enc a) (p.eval (size a)))) ⊆
      (Finset.univ.filter fun c : Fin (p.eval (size a)) → Bool =>
        G' a (outputAfter P noOracle (extendCoins c) (enc a) (p.eval (size a)))) := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact hG a ha hF _ hc
  have hcard := Finset.card_le_card hsub
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

/-! ### TU-appendable vectors used with Theorem 11 -/

/-- Multiplying the rows of a TU matrix by signs keeps it TU. -/
theorem tu_signRows {m n : Type*} (s : m → SignType) {A : Matrix m n ℤ}
    (hA : A.IsTotallyUnimodular) :
    (Matrix.of fun i j => (s i : ℤ) * A i j).IsTotallyUnimodular := by
  rw [Matrix.isTotallyUnimodular_iff] at hA ⊢
  intro k f g
  obtain ⟨t, ht⟩ := hA k f g
  have hsub : (Matrix.of fun i j => (s i : ℤ) * A i j).submatrix f g =
      Matrix.diagonal (fun i => (s (f i) : ℤ)) * A.submatrix f g := by
    ext i j
    simp [Matrix.diagonal_mul]
  rw [hsub, Matrix.det_mul, Matrix.det_diagonal, ← ht]
  refine ⟨(∏ i, s (f i)) * t, ?_⟩
  have hc : ∀ x : SignType, (SignType.castHom x : ℤ) = (x : ℤ) := fun _ => rfl
  rw [SignType.coe_mul, ← hc, map_prod]
  simp only [hc]

theorem app_neg {k n : ℕ} {T : Matrix (Fin k) (Fin n) ℤ} {d : Fin n → ℤ}
    (h : IsTUAppendable T d) : IsTUAppendable T (-d) := by
  have := tu_signRows (Sum.elim (fun _ : Fin 1 => (-1 : SignType)) (fun _ : Fin k => 1)) h
  unfold IsTUAppendable
  convert this using 1
  ext i j
  rcases i with i | i <;>
    simp [Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.replicateRow_apply]

theorem app_row {k n : ℕ} {T : Matrix (Fin k) (Fin n) ℤ} (hT : T.IsTotallyUnimodular)
    (u : Fin k) : IsTUAppendable T (T u) := by
  have := hT.submatrix (Sum.elim (fun _ : Fin 1 => u) id) id
  unfold IsTUAppendable
  convert this using 1
  ext i j
  rcases i with i | i <;>
    simp [Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.replicateRow_apply]

theorem app_unit {k n : ℕ} {T : Matrix (Fin k) (Fin n) ℤ} (hT : T.IsTotallyUnimodular)
    (e : Fin n) : IsTUAppendable T (Pi.single e 1) := by
  have h := hT.fromRows_unitlike (B := Matrix.replicateRow (Fin 1) (Pi.single e (1 : ℤ)))
    (fun _ _ => ⟨e, 1, by funext j; simp [Matrix.replicateRow]⟩)
  have := h.submatrix (Sum.swap : Fin 1 ⊕ Fin k → Fin k ⊕ Fin 1) id
  unfold IsTUAppendable
  convert this using 1
  ext i j
  rcases i with i | i <;>
    simp [Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.replicateRow_apply]

/-! ### Theorem 11 (ii) for a CCTU instance -/

/-- The R-CCTU problem with `R = {r mod m}` of a CCTU instance. -/
abbrev toR (P : OInst) : RInst :=
  { k := P.k, n := P.n, T := P.T, b := P.b, m := P.m, γ := P.γ,
    R := {(P.r % (P.m : ℤ)).toNat} }

theorem toR_isSol (P : OInst) (hm : 0 < P.m) (x : Fin P.n → ℤ) :
    (toR P).IsSol x ↔ P.IsSol x := by
  have h0 : 0 ≤ P.r % (P.m : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hm.ne')
  have h1 : (((P.r % (P.m : ℤ)).toNat : ℕ) : ℤ) = P.r % (P.m : ℤ) := Int.toNat_of_nonneg h0
  have h2 : P.r % (P.m : ℤ) ≡ P.r [ZMOD (P.m : ℤ)] := Int.mod_modEq _ _
  simp only [RInst.IsSol, RInst.Relaxed, toR, Finset.mem_singleton, exists_eq_left, h1]
  exact and_congr Iff.rfl ⟨fun h => h.trans h2, fun h => h.trans h2.symm⟩

/-- Proximity (Theorem 11 (ii)) for a feasible CCTU instance with objective `c'` and an optimal
solution `x₀` of its relaxation: an optimal solution `x` with `|xᵢ − x₀ᵢ| ≤ m − 1` and
`|T_u (x − x₀)| ≤ m − 1`. -/
theorem prox (P : OInst) (hV : P.Valid) (hF : P.Feasible) (c' : Fin P.n → ℤ)
    (x₀ : Fin P.n → ℤ) (hx₀ : P.T *ᵥ x₀ ≤ P.b)
    (hopt : ∀ y, P.T *ᵥ y ≤ P.b → c' ⬝ᵥ x₀ ≤ c' ⬝ᵥ y) :
    ∃ x, P.IsSol x ∧ (∀ y, P.IsSol y → c' ⬝ᵥ x ≤ c' ⬝ᵥ y) ∧
      (∀ e, |(x - x₀) e| ≤ ((P.m - 1 : ℕ) : ℤ)) ∧
      (∀ u, |(P.T *ᵥ (x - x₀)) u| ≤ ((P.m - 1 : ℕ) : ℤ)) := by
  have hm : 0 < P.m := hV.2
  have hQV : (toR P).Valid := by
    refine ⟨hV.1, hm, fun r hr => ?_⟩
    have hr' : r = (P.r % (P.m : ℤ)).toNat := Finset.mem_singleton.1 hr
    have h0 : 0 ≤ P.r % (P.m : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hm.ne')
    have h1 : (((P.r % (P.m : ℤ)).toNat : ℕ) : ℤ) = P.r % (P.m : ℤ) := Int.toNat_of_nonneg h0
    have h2 : P.r % (P.m : ℤ) < P.m := Int.emod_lt_of_pos _ (by exact_mod_cast hm)
    change r < P.m
    omega
  have hQF : (toR P).Feasible := by
    obtain ⟨x, hx⟩ := hF
    exact ⟨x, (toR_isSol P hm x).2 hx⟩
  obtain ⟨x, ⟨hxs, hxo⟩, hd⟩ :=
    Supplement.theorem_11_ii (toR P) c' hQV hQF x₀ ⟨hx₀, hopt⟩
  have hcard : ((toR P).m : ℤ) - (toR P).R.card = ((P.m - 1 : ℕ) : ℤ) := by
    simp only [Finset.card_singleton]
    omega
  have hT : (toR P).T.IsTotallyUnimodular := hV.1
  refine ⟨x, (toR_isSol P hm x).1 hxs, fun y hy => hxo y ((toR_isSol P hm y).2 hy),
    fun e => abs_le.2 ⟨?_, ?_⟩, fun u => abs_le.2 ⟨?_, ?_⟩⟩
  · have := hd _ (app_neg (app_unit hT e))
    have hs : Pi.single e (1 : ℤ) ⬝ᵥ (x - x₀) = (x - x₀) e := by simp
    rw [hcard, neg_dotProduct, hs] at this
    linarith
  · have := hd _ (app_unit hT e)
    have hs : Pi.single e (1 : ℤ) ⬝ᵥ (x - x₀) = (x - x₀) e := by simp
    rwa [hcard, hs] at this
  · have := hd _ (app_neg (app_row hT u))
    rw [hcard, neg_dotProduct] at this
    change -((P.T *ᵥ (x - x₀)) u) ≤ _ at this
    linarith
  · have := hd _ (app_row hT u)
    rwa [hcard] at this

/-! ### Correctness of the answer of the reduction program -/

/-- Feasible + an integer ray of the relaxation ⇒ unbounded (Lemma 72, the easy direction). -/
theorem unbounded_of_ray (P : OInst) (hm : 0 < P.m) (hF : P.Feasible) (hr : NetCCC.HasRay P) :
    P.Unbounded := by
  obtain ⟨x₁, hT₁, hγ₁⟩ := hF
  obtain ⟨v, hTv, hcv⟩ := hr
  intro M
  set t : ℤ := |P.c ⬝ᵥ x₁ - M| + 1 with ht
  have ht0 : 0 ≤ t := by positivity
  have hm1 : (1 : ℤ) ≤ P.m := by exact_mod_cast hm
  refine ⟨x₁ + ((P.m : ℤ) * t) • v, ⟨?_, ?_⟩, ?_⟩
  · intro u
    have h1 := hT₁ u
    have h2 := hTv u
    simp only [Pi.zero_apply] at h2
    rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : (P.m : ℤ) * t * (P.T *ᵥ v) u ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h2
    linarith
  · rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have : P.γ ⬝ᵥ x₁ + (P.m : ℤ) * t * P.γ ⬝ᵥ v ≡ P.γ ⬝ᵥ x₁ [ZMOD (P.m : ℤ)] := by
      have : P.γ ⬝ᵥ x₁ + (P.m : ℤ) * t * P.γ ⬝ᵥ v =
          P.γ ⬝ᵥ x₁ + (P.m : ℤ) * (t * P.γ ⬝ᵥ v) := by ring
      rw [this]
      exact Int.modEq_add_fac_self
    exact this.trans hγ₁
  · rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hcv' : P.c ⬝ᵥ v ≤ -1 := by omega
    have h3a : (P.m : ℤ) * t * P.c ⬝ᵥ v ≤ (P.m : ℤ) * t * (-1) :=
      mul_le_mul_of_nonneg_left hcv' (by positivity)
    have h3b : t ≤ (P.m : ℤ) * t := le_mul_of_one_le_left ht0 hm1
    have h3 : (P.m : ℤ) * t * P.c ⬝ᵥ v ≤ -t := by linarith
    have h4 : P.c ⬝ᵥ x₁ - M < t := by
      have := le_abs_self (P.c ⬝ᵥ x₁ - M)
      linarith
    linarith

theorem reduced_solved (P : OInst) (hV : P.Valid) (hF : P.Feasible) (out : List ℤ)
    (h : NetCCC.ReducedOut P out) : P.SolvedOut out := by
  have hm : 0 < P.m := hV.2
  rcases h with ⟨hr, rfl⟩ | ⟨tree, arc, hR, x₀, ⟨hx₀, hopt⟩, f, ⟨hf, hfmin⟩, rfl⟩ |
      ⟨rfl, tree, arc, hR, x₀, hx₀, hinf⟩
  · exact Or.inl ⟨unbounded_of_ray P hm hF hr, rfl⟩
  · -- the CCC minimizer, mapped back, is a minimizer
    have hb : 0 ≤ P.b - P.T *ᵥ x₀ := sub_nonneg.2 hx₀
    have C := NetCCC.claim_37 P.T tree arc hR (P.b - P.T *ᵥ x₀) P.c P.γ P.m
      (P.r - P.γ ⬝ᵥ x₀) hb
    obtain ⟨hTX, hcX, hγX⟩ := C.1 f hf
    refine Or.inr ⟨x₀ + NetCCC.cccToX f, ⟨⟨?_, ?_⟩, fun y hy => ?_⟩, rfl⟩
    · rw [mulVec_add]
      intro u
      have := hTX u
      simp only [Pi.sub_apply] at this
      simp only [Pi.add_apply]
      linarith
    · rw [dotProduct_add]
      have := Int.ModEq.add_left (P.γ ⬝ᵥ x₀) hγX
      rwa [add_sub_cancel] at this
    · obtain ⟨x, hxs, hxo, hxe, hxu⟩ := prox P hV hF P.c x₀ hx₀ hopt
      have hTx' : P.T *ᵥ (x - x₀) ≤ P.b - P.T *ᵥ x₀ := by
        rw [mulVec_sub]
        intro u
        have := hxs.1 u
        simp only [Pi.sub_apply]
        linarith
      have hγx' : P.γ ⬝ᵥ (x - x₀) ≡ P.r - P.γ ⬝ᵥ x₀ [ZMOD (P.m : ℤ)] := by
        rw [dotProduct_sub]
        exact Int.ModEq.sub_right _ hxs.2
      obtain ⟨g, hg, -, hgl⟩ := C.2 (x - x₀) hTx' hxu hxe hγx'
      have h1 := hfmin g hg
      have h2 := hxo y hy
      rw [dotProduct_add, hcX]
      rw [hgl, dotProduct_sub] at h1
      linarith
  · -- an infeasible CCC contradicts proximity
    exfalso
    apply hinf
    have hb : 0 ≤ P.b - P.T *ᵥ x₀ := sub_nonneg.2 hx₀
    have C := NetCCC.claim_37 P.T tree arc hR (P.b - P.T *ᵥ x₀) P.c P.γ P.m
      (P.r - P.γ ⬝ᵥ x₀) hb
    obtain ⟨x, hxs, -, hxe, hxu⟩ :=
      prox P hV hF 0 x₀ hx₀ (fun y _ => by simp only [zero_dotProduct, le_refl])
    have hTx' : P.T *ᵥ (x - x₀) ≤ P.b - P.T *ᵥ x₀ := by
      rw [mulVec_sub]
      intro u
      have := hxs.1 u
      simp only [Pi.sub_apply]
      linarith
    have hγx' : P.γ ⬝ᵥ (x - x₀) ≡ P.r - P.γ ⬝ᵥ x₀ [ZMOD (P.m : ℤ)] := by
      rw [dotProduct_sub]
      exact Int.ModEq.sub_right _ hxs.2
    obtain ⟨g, hg, -⟩ := C.2 (x - x₀) hTx' hxu hxe hγx'
    exact ⟨g, hg⟩

end CongruencyTU.SK35

open CongruencyTU

theorem solution :
    ∀ m : ℕ, 0 < m →
      RandSolves OInst.enc (fun P => P.enc.length + P.cNorm)
        (fun P => P.Valid ∧ P.m = m ∧ IsNetworkMatrix P.T) (fun P => P.n)
        (fun P => P.Feasible) OInst.SolvedOut := by
  intro m hm
  have h36 := NetCCC.lemma_36 m hm (NetCCC.lemma_39 m hm NetCCC.theorem_38)
  exact SK35.randSolves_mono h36 fun P hP hF out hout =>
    SK35.reduced_solved P hP.1 hF out hout
