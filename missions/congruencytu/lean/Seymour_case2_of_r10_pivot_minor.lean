import Mathlib
import Definitions.Def_CongruencyTU_PivotMinor
import Definitions.Def_CongruencyTU_Seymour

namespace CongruencyTU
namespace R10Class

open Matrix

/-- `C` is `M` with rows and columns permuted and negated. -/
def Rep {k n : ℕ} (C : Matrix (Fin k) (Fin n) ℤ) (M : Matrix (Fin 5) (Fin 5) ℤ) : Prop :=
  ∃ (σ : Fin 5 → Fin k) (τ : Fin 5 → Fin n), Function.Bijective σ ∧ Function.Bijective τ ∧
    ∃ s t : Fin 5 → ℤ, (∀ a, s a = 1 ∨ s a = -1) ∧ (∀ b, t b = 1 ∨ t b = -1) ∧
      ∀ a b, C (σ a) (τ b) = s a * t b * M a b

def Good {k n : ℕ} (C : Matrix (Fin k) (Fin n) ℤ) : Prop := Rep C baseR10 ∨ Rep C baseR12

theorem Good.of_baseR10 {C : Matrix (Fin 5) (Fin 5) ℤ} (σ τ : Fin 5 → Fin 5) (s t : Fin 5 → ℤ)
    (hσ : Function.Injective σ) (hτ : Function.Injective τ)
    (hs : ∀ a, s a = 1 ∨ s a = -1) (ht : ∀ b, t b = 1 ∨ t b = -1)
    (h : ∀ a b, C (σ a) (τ b) = s a * t b * baseR10 a b) : Good C :=
  Or.inl ⟨σ, τ, Finite.injective_iff_bijective.1 hσ, Finite.injective_iff_bijective.1 hτ,
    s, t, hs, ht, h⟩

theorem Good.of_baseR12 {C : Matrix (Fin 5) (Fin 5) ℤ} (σ τ : Fin 5 → Fin 5) (s t : Fin 5 → ℤ)
    (hσ : Function.Injective σ) (hτ : Function.Injective τ)
    (hs : ∀ a, s a = 1 ∨ s a = -1) (ht : ∀ b, t b = 1 ∨ t b = -1)
    (h : ∀ a b, C (σ a) (τ b) = s a * t b * baseR12 a b) : Good C :=
  Or.inr ⟨σ, τ, Finite.injective_iff_bijective.1 hσ, Finite.injective_iff_bijective.1 hτ,
    s, t, hs, ht, h⟩

theorem pc_baseR10_00 : Good (pivot baseR10 0 0) :=
  Good.of_baseR10 ![0, 1, 3, 2, 4] ![0, 4, 2, 3, 1] ![1, -1, 1, 1, -1] ![-1, 1, -1, -1, 1] (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pc_baseR10_01 : Good (pivot baseR10 0 1) :=
  Good.of_baseR12 ![2, 0, 1, 3, 4] ![4, 0, 1, 2, 3] ![1, 1, -1, -1, 1] ![1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pc_baseR10_04 : Good (pivot baseR10 0 4) :=
  Good.of_baseR12 ![3, 0, 1, 2, 4] ![1, 4, 0, 2, 3] ![1, 1, 1, -1, -1] ![1, 1, -1, -1, 1] (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pc_baseR10_10 : Good (pivot baseR10 1 0) :=
  Good.of_baseR12 ![4, 0, 1, 2, 3] ![2, 4, 0, 1, 3] ![1, -1, 1, 1, -1] ![1, 1, 1, -1, -1] (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pc_baseR10_11 : Good (pivot baseR10 1 1) :=
  Good.of_baseR10 ![0, 1, 2, 4, 3] ![2, 1, 0, 3, 4] ![1, -1, 1, -1, -1] ![-1, 1, -1, 1, 1] (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pc_baseR10_12 : Good (pivot baseR10 1 2) :=
  Good.of_baseR12 ![3, 0, 1, 2, 4] ![0, 4, 1, 2, 3] ![1, 1, 1, -1, -1] ![1, -1, -1, 1, 1] (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pc_baseR10_21 : Good (pivot baseR10 2 1) :=
  Good.of_baseR12 ![0, 1, 2, 3, 4] ![3, 0, 1, 2, 4] ![1, -1, 1, 1, -1] ![1, 1, 1, -1, -1] (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pc_baseR10_22 : Good (pivot baseR10 2 2) :=
  Good.of_baseR10 ![0, 3, 2, 1, 4] ![4, 1, 2, 3, 0] ![1, -1, 1, -1, 1] ![-1, 1, -1, 1, -1] (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pc_baseR10_23 : Good (pivot baseR10 2 3) :=
  Good.of_baseR12 ![4, 0, 1, 2, 3] ![1, 4, 0, 2, 3] ![1, -1, 1, 1, -1] ![1, 1, -1, -1, 1] (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pc_baseR10_32 : Good (pivot baseR10 3 2) :=
  Good.of_baseR12 ![1, 0, 2, 3, 4] ![4, 0, 1, 2, 3] ![1, -1, -1, 1, 1] ![1, -1, 1, 1, -1] (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pc_baseR10_33 : Good (pivot baseR10 3 3) :=
  Good.of_baseR10 ![0, 1, 4, 3, 2] ![1, 0, 2, 3, 4] ![1, 1, -1, 1, -1] ![-1, -1, 1, -1, 1] (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pc_baseR10_34 : Good (pivot baseR10 3 4) :=
  Good.of_baseR12 ![0, 1, 2, 3, 4] ![2, 0, 1, 3, 4] ![1, -1, 1, 1, -1] ![1, 1, -1, -1, 1] (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pc_baseR10_40 : Good (pivot baseR10 4 0) :=
  Good.of_baseR12 ![1, 0, 2, 3, 4] ![3, 0, 1, 2, 4] ![1, -1, -1, 1, 1] ![1, 1, 1, -1, -1] (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pc_baseR10_43 : Good (pivot baseR10 4 3) :=
  Good.of_baseR12 ![2, 0, 1, 3, 4] ![0, 4, 1, 2, 3] ![1, 1, -1, -1, 1] ![1, -1, -1, 1, 1] (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pc_baseR10_44 : Good (pivot baseR10 4 4) :=
  Good.of_baseR10 ![0, 2, 1, 3, 4] ![3, 1, 2, 0, 4] ![1, -1, -1, 1, -1] ![-1, 1, 1, -1, 1] (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pc_baseR12_00 : Good (pivot baseR12 0 0) :=
  Good.of_baseR12 ![0, 1, 2, 3, 4] ![0, 3, 4, 1, 2] ![1, -1, -1, -1, -1] ![-1, 1, 1, 1, 1] (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pc_baseR12_01 : Good (pivot baseR12 0 1) :=
  Good.of_baseR12 ![0, 1, 3, 2, 4] ![3, 1, 4, 0, 2] ![1, -1, 1, 1, -1] ![1, -1, 1, 1, 1] (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pc_baseR12_02 : Good (pivot baseR12 0 2) :=
  Good.of_baseR12 ![0, 1, 2, 4, 3] ![4, 3, 2, 1, 0] ![1, -1, -1, 1, 1] ![1, 1, -1, 1, 1] (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pc_baseR12_03 : Good (pivot baseR12 0 3) :=
  Good.of_baseR12 ![0, 1, 3, 2, 4] ![1, 0, 2, 3, 4] ![1, 1, -1, -1, 1] ![1, 1, 1, -1, 1] (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pc_baseR12_04 : Good (pivot baseR12 0 4) :=
  Good.of_baseR12 ![0, 1, 2, 4, 3] ![2, 1, 0, 3, 4] ![1, 1, 1, -1, -1] ![1, 1, 1, 1, -1] (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pc_baseR12_10 : Good (pivot baseR12 1 0) :=
  Good.of_baseR12 ![3, 0, 2, 1, 4] ![0, 4, 3, 1, 2] ![1, 1, 1, -1, 1] ![1, 1, 1, -1, -1] (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pc_baseR12_11 : Good (pivot baseR12 1 1) :=
  Good.of_baseR10 ![0, 3, 2, 1, 4] ![4, 3, 0, 2, 1] ![1, -1, 1, -1, -1] ![1, -1, 1, -1, -1] (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pc_baseR12_12 : Good (pivot baseR12 1 2) :=
  Good.of_baseR10 ![0, 2, 1, 4, 3] ![3, 2, 1, 0, 4] ![1, -1, -1, 1, -1] ![1, -1, -1, 1, -1] (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pc_baseR12_20 : Good (pivot baseR12 2 0) :=
  Good.of_baseR12 ![4, 0, 1, 2, 3] ![0, 4, 1, 3, 2] ![1, 1, 1, -1, 1] ![1, 1, 1, -1, -1] (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pc_baseR12_22 : Good (pivot baseR12 2 2) :=
  Good.of_baseR10 ![0, 1, 2, 3, 4] ![1, 2, 3, 0, 4] ![1, -1, -1, 1, -1] ![1, -1, -1, 1, -1] (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pc_baseR12_23 : Good (pivot baseR12 2 3) :=
  Good.of_baseR10 ![0, 3, 2, 1, 4] ![4, 3, 2, 0, 1] ![1, -1, -1, 1, -1] ![1, -1, -1, 1, -1] (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pc_baseR12_30 : Good (pivot baseR12 3 0) :=
  Good.of_baseR12 ![1, 0, 2, 3, 4] ![0, 1, 2, 4, 3] ![1, 1, 1, -1, 1] ![1, 1, 1, -1, -1] (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pc_baseR12_33 : Good (pivot baseR12 3 3) :=
  Good.of_baseR10 ![0, 1, 4, 3, 2] ![2, 1, 0, 4, 3] ![1, -1, 1, -1, -1] ![1, -1, 1, -1, -1] (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pc_baseR12_34 : Good (pivot baseR12 3 4) :=
  Good.of_baseR10 ![0, 1, 2, 3, 4] ![1, 2, 0, 3, 4] ![1, -1, 1, -1, -1] ![1, -1, 1, -1, -1] (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pc_baseR12_40 : Good (pivot baseR12 4 0) :=
  Good.of_baseR12 ![2, 0, 1, 4, 3] ![0, 3, 2, 4, 1] ![1, 1, 1, -1, 1] ![1, 1, 1, -1, -1] (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pc_baseR12_41 : Good (pivot baseR12 4 1) :=
  Good.of_baseR10 ![0, 1, 4, 3, 2] ![2, 1, 4, 0, 3] ![1, -1, -1, 1, -1] ![1, -1, -1, 1, -1] (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pc_baseR12_44 : Good (pivot baseR12 4 4) :=
  Good.of_baseR10 ![0, 2, 1, 4, 3] ![3, 2, 0, 1, 4] ![1, -1, 1, -1, -1] ![1, -1, 1, -1, -1] (by decide) (by decide) (by decide) (by decide) (by decide)

theorem pc10 (i j : Fin 5) (h : baseR10 i j ≠ 0) : Good (pivot baseR10 i j) := by
  fin_cases i <;> fin_cases j
  · exact pc_baseR10_00
  · exact pc_baseR10_01
  · exact absurd (by decide) h
  · exact absurd (by decide) h
  · exact pc_baseR10_04
  · exact pc_baseR10_10
  · exact pc_baseR10_11
  · exact pc_baseR10_12
  · exact absurd (by decide) h
  · exact absurd (by decide) h
  · exact absurd (by decide) h
  · exact pc_baseR10_21
  · exact pc_baseR10_22
  · exact pc_baseR10_23
  · exact absurd (by decide) h
  · exact absurd (by decide) h
  · exact absurd (by decide) h
  · exact pc_baseR10_32
  · exact pc_baseR10_33
  · exact pc_baseR10_34
  · exact pc_baseR10_40
  · exact absurd (by decide) h
  · exact absurd (by decide) h
  · exact pc_baseR10_43
  · exact pc_baseR10_44

theorem pc12 (i j : Fin 5) (h : baseR12 i j ≠ 0) : Good (pivot baseR12 i j) := by
  fin_cases i <;> fin_cases j
  · exact pc_baseR12_00
  · exact pc_baseR12_01
  · exact pc_baseR12_02
  · exact pc_baseR12_03
  · exact pc_baseR12_04
  · exact pc_baseR12_10
  · exact pc_baseR12_11
  · exact pc_baseR12_12
  · exact absurd (by decide) h
  · exact absurd (by decide) h
  · exact pc_baseR12_20
  · exact absurd (by decide) h
  · exact pc_baseR12_22
  · exact pc_baseR12_23
  · exact absurd (by decide) h
  · exact pc_baseR12_30
  · exact absurd (by decide) h
  · exact absurd (by decide) h
  · exact pc_baseR12_33
  · exact pc_baseR12_34
  · exact pc_baseR12_40
  · exact pc_baseR12_41
  · exact absurd (by decide) h
  · exact absurd (by decide) h
  · exact pc_baseR12_44

theorem Rep.trans {k n : ℕ} {C : Matrix (Fin k) (Fin n) ℤ} {P M : Matrix (Fin 5) (Fin 5) ℤ}
    (h1 : Rep C P) (h2 : Rep P M) : Rep C M := by
  obtain ⟨σ, τ, hσ, hτ, s, t, hs, ht, h⟩ := h1
  obtain ⟨σ', τ', hσ', hτ', s', t', hs', ht', h'⟩ := h2
  refine ⟨σ ∘ σ', τ ∘ τ', hσ.comp hσ', hτ.comp hτ', fun a => s (σ' a) * s' a,
    fun b => t (τ' b) * t' b, fun a => ?_, fun b => ?_, fun a b => ?_⟩
  · rcases hs (σ' a) with x | x <;> rcases hs' a with y | y <;> simp [x, y]
  · rcases ht (τ' b) with x | x <;> rcases ht' b with y | y <;> simp [x, y]
  · simp only [Function.comp, h, h']; ring

theorem Good.trans {k n : ℕ} {C : Matrix (Fin k) (Fin n) ℤ} {P : Matrix (Fin 5) (Fin 5) ℤ}
    (h1 : Rep C P) (h2 : Good P) : Good C :=
  h2.imp h1.trans h1.trans

/-- Pivoting commutes with permuting and negating (the two signs of the pivot swap). -/
theorem Rep.pivot {k n : ℕ} {C : Matrix (Fin k) (Fin n) ℤ} {M : Matrix (Fin 5) (Fin 5) ℤ}
    (h : Rep C M) (i : Fin k) (j : Fin n) (hij : C i j ≠ 0) :
    ∃ a b, M a b ≠ 0 ∧ Rep (CongruencyTU.pivot C i j) (CongruencyTU.pivot M a b) := by
  obtain ⟨σ, τ, hσ, hτ, s, t, hs, ht, h⟩ := h
  obtain ⟨a₀, rfl⟩ := hσ.2 i
  obtain ⟨b₀, rfl⟩ := hτ.2 j
  have hM : M a₀ b₀ ≠ 0 := fun h0 => hij (by rw [h, h0, mul_zero])
  refine ⟨a₀, b₀, hM, σ, τ, hσ, hτ, Function.update s a₀ (t b₀), Function.update t b₀ (s a₀),
    fun a => ?_, fun b => ?_, fun a b => ?_⟩
  · by_cases ha : a = a₀
    · subst ha; simpa using ht b₀
    · simpa [Function.update_of_ne ha] using hs a
  · by_cases hb : b = b₀
    · subst hb; simpa using hs a₀
    · simpa [Function.update_of_ne hb] using ht b
  · have s2 : s a₀ * s a₀ = 1 := by rcases hs a₀ with x | x <;> simp [x]
    have t2 : t b₀ * t b₀ = 1 := by rcases ht b₀ with x | x <;> simp [x]
    simp only [CongruencyTU.pivot, of_apply, hσ.1.eq_iff, hτ.1.eq_iff]
    by_cases ha : a = a₀ <;> by_cases hb : b = b₀
    · subst ha; subst hb
      simp only [and_self, ↓reduceIte, Function.update_self, h]; ring
    · subst ha
      simp only [hb, and_false, ↓reduceIte, Function.update_self, Function.update_of_ne hb, h]
      linear_combination (t b₀ * t b * M a b₀ * M a b) * s2
    · subst hb
      simp only [ha, false_and, ↓reduceIte, Function.update_self, Function.update_of_ne ha, h]
      linear_combination (s a₀ * s a * M a₀ b * M a b) * t2
    · simp only [ha, hb, and_self, ↓reduceIte, Function.update_of_ne ha, Function.update_of_ne hb,
        h]
      linear_combination (-(s a * t b * M a₀ b₀ * M a b₀ * M a₀ b * (t b₀ * t b₀))) * s2 -
        (s a * t b * M a₀ b₀ * M a b₀ * M a₀ b) * t2

theorem Good.pivot {k n : ℕ} {C : Matrix (Fin k) (Fin n) ℤ} (h : Good C) (i : Fin k) (j : Fin n)
    (hij : C i j ≠ 0) : Good (CongruencyTU.pivot C i j) := by
  rcases h with h | h
  · obtain ⟨a, b, hab, h'⟩ := h.pivot i j hij
    exact Good.trans h' (pc10 a b hab)
  · obtain ⟨a, b, hab, h'⟩ := h.pivot i j hij
    exact Good.trans h' (pc12 a b hab)

theorem Good.entry {k n : ℕ} {C : Matrix (Fin k) (Fin n) ℤ} (h : Good C) (i : Fin k) (j : Fin n)
    (hij : C i j ≠ 0) : C i j = 1 ∨ C i j = -1 := by
  have key : ∀ M : Matrix (Fin 5) (Fin 5) ℤ, (∀ a b, M a b ≠ 0 → M a b = 1 ∨ M a b = -1) →
      Rep C M → C i j = 1 ∨ C i j = -1 := by
    intro M hM ⟨σ, τ, hσ, hτ, s, t, hs, ht, h⟩
    obtain ⟨a, rfl⟩ := hσ.2 i
    obtain ⟨b, rfl⟩ := hτ.2 j
    have h0 : M a b ≠ 0 := fun h0 => hij (by rw [h, h0, mul_zero])
    rcases hs a with x | x <;> rcases ht b with y | y <;> rcases hM a b h0 with z | z <;>
      simp [h, x, y, z]
  rcases h with h | h
  · exact key _ (fun a b => by fin_cases a <;> fin_cases b <;> decide) h
  · exact key _ (fun a b => by fin_cases a <;> fin_cases b <;> decide) h

/-- The class is closed under pivoting backwards. -/
theorem Good.of_pivot {k n : ℕ} {T : Matrix (Fin k) (Fin n) ℤ} (i : Fin k) (j : Fin n)
    (hij : T i j ≠ 0) (h : Good (CongruencyTU.pivot T i j)) : Good T := by
  have hp : CongruencyTU.pivot T i j i j = -T i j := by simp [CongruencyTU.pivot]
  have hpne : CongruencyTU.pivot T i j i j ≠ 0 := by rw [hp]; simpa using hij
  have he : T i j = 1 ∨ T i j = -1 := by
    rcases h.entry i j hpne with x | x <;> rw [hp] at x <;> omega
  have e2 : T i j * T i j = 1 := by rcases he with x | x <;> simp [x]
  have h2 := h.pivot i j hpne
  have back : ∀ a b, T a b = (if a = i then -1 else 1) * (if b = j then -1 else 1) *
      CongruencyTU.pivot (CongruencyTU.pivot T i j) i j a b := by
    intro a b
    by_cases ha : a = i <;> by_cases hb : b = j
    · subst ha; subst hb; simp [CongruencyTU.pivot]
    · subst ha
      simp only [CongruencyTU.pivot, of_apply, hb, and_self, and_false, ↓reduceIte]
      linear_combination (-T a b) * e2
    · subst hb
      simp only [CongruencyTU.pivot, of_apply, ha, and_self, false_and, ↓reduceIte]
      linear_combination (-T a b) * e2
    · simp only [CongruencyTU.pivot, of_apply, ha, hb, and_self, false_and, and_false, ↓reduceIte]
      linear_combination (-(T i b * T a j * T i j)) * e2
  have flip : ∀ M, Rep (CongruencyTU.pivot (CongruencyTU.pivot T i j) i j) M → Rep T M := by
    intro M ⟨σ, τ, hσ, hτ, s, t, hs, ht, h'⟩
    refine ⟨σ, τ, hσ, hτ, fun a => (if σ a = i then -1 else 1) * s a,
      fun b => (if τ b = j then -1 else 1) * t b, fun a => ?_, fun b => ?_, fun a b => ?_⟩
    · rcases hs a with x | x <;> by_cases c : σ a = i <;> simp [x, c]
    · rcases ht b with x | x <;> by_cases c : τ b = j <;> simp [x, c]
    · rw [back, h']; ring
  exact h2.imp (flip _) (flip _)

theorem Good.of_reach {k n : ℕ} {C D : Matrix (Fin k) (Fin n) ℤ}
    (h : Relation.ReflTransGen PivotStep C D) (hD : Good D) : Good C := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hD
  | head hstep _ ih =>
    obtain ⟨i, j, hij, rfl⟩ := hstep
    exact Good.of_pivot i j hij ih

end R10Class
end CongruencyTU

open CongruencyTU

theorem solution :
    ∀ C : Matrix (Fin 5) (Fin 5) ℤ, HasPivotMinor C baseR10 → SeymourCase2 C := by
  intro C ⟨D, hreach, σ, τ, hσ, hτ, s, t, hs, ht, h⟩
  have hD : R10Class.Good D := by
    refine R10Class.Good.of_baseR10 σ τ s t hσ hτ hs ht fun a b => ?_
    have s2 : s a * s a = 1 := by rcases hs a with x | x <;> simp [x]
    have t2 : t b * t b = 1 := by rcases ht b with x | x <;> simp [x]
    rw [h]
    linear_combination (-(D (σ a) (τ b) * (t b * t b))) * s2 - D (σ a) (τ b) * t2
  have hC := R10Class.Good.of_reach hreach hD
  have reduce : ∀ M, R10Class.Rep C M → ReducesTo C M := by
    intro M ⟨σ, τ, hσ, hτ, s, t, hs, ht, h⟩
    refine ⟨(Finset.univ, Finset.univ), Relation.ReflTransGen.refl, σ, τ, hσ.1, hτ.1,
      by simp [hσ.2.range_eq], by simp [hτ.2.range_eq], s, t, hs, ht, fun a b => ?_⟩
    have s2 : s a * s a = 1 := by rcases hs a with x | x <;> simp [x]
    have t2 : t b * t b = 1 := by rcases ht b with x | x <;> simp [x]
    rw [h]
    linear_combination (M a b * (t b * t b)) * s2 + M a b * t2
  exact hC.imp (reduce _) (reduce _)
