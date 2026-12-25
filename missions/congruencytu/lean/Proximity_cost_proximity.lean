import Mathlib
import Definitions.Def_CongruencyTU_Machine
import Definitions.Def_CongruencyTU_Instance
import Definitions.Def_CongruencyTU_Core
import Definitions.Def_CongruencyTU_Network
import Definitions.Def_CongruencyTU_Appendable
import Definitions.Def_CongruencyTU_Pattern
import Theorems.Thm_CongruencyTU_lemma_7
import Theorems.Thm_CongruencyTU_lemma_8

open Matrix
set_option autoImplicit false

namespace CongruencyTU.M13

open CongruencyTU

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

end CongruencyTU.M13

open CongruencyTU CongruencyTU.M13

theorem solution :
    ∀ {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ) (b : Fin k → ℤ), T.IsTotallyUnimodular →
      ∀ {m : ℕ}, 0 < m → ∀ (γ c : Fin n → ℤ) (r : ℤ) (x0 y : Fin n → ℤ), T *ᵥ x0 ≤ b →
        (∀ x, T *ᵥ x ≤ b → c ⬝ᵥ x0 ≤ c ⬝ᵥ x) → T *ᵥ y ≤ b → γ ⬝ᵥ y ≡ r [ZMOD (m : ℤ)] →
        ∃ z, T *ᵥ z ≤ b ∧ γ ⬝ᵥ z ≡ r [ZMOD (m : ℤ)] ∧ c ⬝ᵥ z ≤ c ⬝ᵥ y ∧
          ∀ d, IsTUAppendable T d → |d ⬝ᵥ z - d ⬝ᵥ x0| ≤ ((m - 1 : ℕ) : ℤ) := by
  intro k n T b hT m hm γ c r x0 y h0 hmin hy hyc
  exact cost_proximity h8_of_lemma_8 h7_of_lemma_7 T b hT hm γ c r x0 y h0 hmin hy hyc
