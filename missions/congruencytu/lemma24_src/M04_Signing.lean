import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! A parity form of column signing for a totally unimodular matrix.
Eliminate a column participating in an even row. If there is no such
pivot, an arbitrary odd column can be removed and reinserted with sign +1. -/
namespace CongruencyTUProof
open Matrix
set_option autoImplicit false

variable {I J : Type*}

def Small (z : ℤ) : Prop := -1 ≤ z ∧ z ≤ 1

theorem small_of_sign {z : ℤ} (h : z ∈ Set.range (SignType.cast : SignType → ℤ)) :
    Small z := by
  obtain ⟨s,rfl⟩ := h
  cases s <;> unfold Small <;> decide

theorem sign_of_small {z : ℤ} (h : Small z) :
    z ∈ Set.range (SignType.cast : SignType → ℤ) := by
  have : z = -1 ∨ z = 0 ∨ z = 1 := by unfold Small at h; omega
  exact this.elim (fun e => ⟨.neg,e.symm⟩) fun h' =>
    h'.elim (fun e => ⟨.zero,e.symm⟩) (fun e => ⟨.pos,e.symm⟩)

variable {A : Matrix I J ℤ} {i : I} {j : J}

theorem pivot_unit (tu : A.IsTotallyUnimodular) (nz : A i j ≠ 0) :
    A i j = -1 ∨ A i j = 1 := by
  obtain ⟨hl,hu⟩ := small_of_sign (tu.apply i j)
  omega

/-- Schur complement with the newly zero row and column left in place.
Keeping the index types fixed lets us induct on the odd support. -/
def eliminate (A : Matrix I J ℤ) (i : I) (j : J) : Matrix I J ℤ :=
  A - A i j • vecMulVec (A.col j) (A i)

theorem eliminate_tu (tu : A.IsTotallyUnimodular) (nz : A i j ≠ 0) :
    (eliminate A i j).IsTotallyUnimodular := by
  refine (isTotallyUnimodular_iff _).mpr fun n f g => ?_
  let D : Matrix (Fin 1) (Fin 1) ℤ := of fun _ _ => A i j
  let B : Matrix (Fin n) (Fin 1) ℤ := of fun k _ => A (f k) j
  let C : Matrix (Fin 1) (Fin n) ℤ := of fun _ k => A i (g k)
  have hs : A i j * A i j = 1 := (pivot_unit tu nz).elim
    (fun e => by rw [e]; decide) (fun e => by rw [e]; decide)
  have hD : D * D = 1 := Matrix.ext fun u v => by
    simpa [Matrix.mul_apply, D, Matrix.one_apply, Subsingleton.elim u v] using hs
  let _ : Invertible D := ⟨D,hD,hD⟩
  have hm := (isTotallyUnimodular_iff_fintype A).mp tu (Fin n ⊕ Fin 1)
    (Sum.elim f (fun _ => i)) (Sum.elim g (fun _ => j))
  have block : A.submatrix (Sum.elim f (fun _ : Fin 1 => i)) (Sum.elim g (fun _ : Fin 1 => j)) =
      fromBlocks (A.submatrix f g) B C D :=
    Matrix.ext fun x y => by cases x <;> cases y <;> rfl
  rw [block, det_fromBlocks₂₂, invOf_eq_right_inv hD, det_fin_one] at hm
  have schur : (eliminate A i j).submatrix f g = A.submatrix f g - B * D * C :=
    Matrix.ext fun x y => by simp [eliminate, submatrix_apply, vecMulVec, B, D, C,
      Matrix.mul_apply, Matrix.col, mul_comm, mul_left_comm]
  rw [← schur, show D 0 0 = A i j from rfl] at hm
  obtain ⟨t,ht⟩ := tu.apply i j
  obtain ⟨s,hsg⟩ := hm
  exact ⟨t*s,by rw [SignType.coe_mul, ht, hsg, ← mul_assoc, hs, one_mul]⟩

section
variable [Fintype J] [DecidableEq J]

/-- Changing just the pivot variable implements elimination on every row. -/
theorem eliminate_mul (A : Matrix I J ℤ) (i : I) (j : J) (v : J → ℤ) :
    eliminate A i j *ᵥ v =
      A *ᵥ (v - Pi.single j (A i j * (A *ᵥ v) i)) := by
  simp only [eliminate, sub_mulVec, smul_mulVec, vecMulVec_mulVec, mulVec_sub,
    mulVec_single]
  exact congrArg (A *ᵥ v - ·) (funext fun k =>
    (show A i j * (A k j * (A *ᵥ v) i) = A k j * (A i j * (A *ᵥ v) i)
      from mul_left_comm _ _ _))

omit [Fintype J] [DecidableEq J] in
theorem parity_decompose {z w : J → ℤ} (h : ∀ j, w j % 2 = z j % 2) :
    ∃ x : J → ℤ, z - w = (2 : ℤ) • x := by
  refine ⟨fun j => (z j - w j) / 2, funext fun j => ?_⟩
  change z j - w j = 2 * ((z j - w j) / 2)
  specialize h j
  omega

omit [DecidableEq J] in
theorem dot_congr_two {z w : J → ℤ} (h : ∀ j, w j % 2 = z j % 2) (row : J → ℤ) :
    (row ⬝ᵥ w) % 2 = (row ⬝ᵥ z) % 2 := by
  obtain ⟨x,hx⟩ := parity_decompose h
  have e := congrArg (dotProduct row) hx
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at e
  omega

theorem drop_parity (A : Matrix I J ℤ) {z w : J → ℤ}
    (h : ∀ l, w l % 2 = (z - Pi.single j 1 : J → ℤ) l % 2) (i : I) :
    (A *ᵥ w) i % 2 = ((A *ᵥ z) i - A i j) % 2 := by
  have he : (A *ᵥ w) i % 2 = (A *ᵥ (z - Pi.single j 1)) i % 2 := dot_congr_two h (A i)
  rwa [mulVec_sub, mulVec_single_one] at he

omit [Fintype J] in
theorem restore_parity {z w : J → ℤ}
    (h : ∀ l, w l % 2 = (z - Pi.single j 1 : J → ℤ) l % 2)
    {t : ℤ} (ht : t % 2 = 1) (l : J) :
    (w - Pi.single j t : J → ℤ) l % 2 = z l % 2 := by
  specialize h l
  by_cases e : l = j <;> simp [e] at h ⊢ <;> omega

/-- A representative of the prescribed coordinate parities with every
row evaluation between -1 and 1. No bound on w itself is needed here. -/
def Signable (A : Matrix I J ℤ) (z : J → ℤ) : Prop :=
  ∃ w : J → ℤ, (∀ l, w l % 2 = z l % 2) ∧ ∀ i, Small ((A *ᵥ w) i)

theorem restore_pivot (tu : A.IsTotallyUnimodular) {z : J → ℤ}
    (even : (A *ᵥ z) i % 2 = 0) (nz : A i j ≠ 0)
    (ih : Signable (eliminate A i j) (z - Pi.single j 1)) :
    Signable A z := by
  obtain ⟨w, hw, hs⟩ := ih
  rw [eliminate_mul] at hs
  refine ⟨_,restore_parity hw ?_,hs⟩
  have e := drop_parity A hw i
  rcases pivot_unit tu nz with h | h <;> rw [h] at e ⊢ <;> omega

theorem restore_odd (tu : A.IsTotallyUnimodular) {z : J → ℤ}
    (noPivot : ¬∃ i, (A *ᵥ z) i % 2 = 0 ∧ A i j ≠ 0)
    (ih : Signable A (z - Pi.single j 1)) :
    Signable A z := by
  obtain ⟨w, hw, hs⟩ := ih
  refine ⟨_,restore_parity hw (t := 1) rfl,fun i => ?_⟩
  rw [mulVec_sub,mulVec_single_one,Pi.sub_apply,Matrix.col_apply]
  suffices ∀ x y a : ℤ, (-1 ≤ x ∧ x ≤ 1) → (-1 ≤ a ∧ a ≤ 1) →
      x % 2 = (y-a) % 2 → (y % 2 = 0 → a = 0) → -1 ≤ x-a ∧ x-a ≤ 1 from
    this _ _ _ (hs i) (small_of_sign (tu.apply i j)) (drop_parity A hw i)
      (fun he => Classical.byContradiction fun hn => noPivot ⟨i,he,hn⟩)
  omega

theorem signable_on (tu : A.IsTotallyUnimodular) (z : J → ℤ)
    (S : Finset J) (supp : ∀ l ∉ S, z l % 2 = 0) : Signable A z := by
  induction S using Finset.induction_on generalizing A z
  case insert j S _ ih =>
    by_cases hj : z j % 2 = 0
    · exact ih tu z fun l hl => if h : l = j then h.symm ▸ hj else
        supp l (by simp [h,hl])
    have hdec : ∀ l ∉ S, (z - Pi.single j 1 : J → ℤ) l % 2 = 0 :=
      fun l hl => if h : l = j then by simp [h]; omega
      else by simpa [h] using supp l (by simp [h,hl])
    exact Classical.byCases (p := ∃ i, (A *ᵥ z) i % 2 = 0 ∧ A i j ≠ 0)
      (fun h => h.elim fun _ e =>
        restore_pivot tu e.1 e.2 (ih (eliminate_tu tu e.2) _ hdec))
      (fun h => restore_odd tu h (ih tu _ hdec))
  exact ⟨0,fun l => (supp l (Finset.notMem_empty l)).symm,
    by simp [Small]⟩

theorem signable (tu : A.IsTotallyUnimodular) (z : J → ℤ) :
    Signable A z := signable_on tu z .univ (fun l h => (h (Finset.mem_univ l)).elim)

/-- The column form of Ghouila-Houri, for an arbitrary parity vector rather
than an explicit subset of columns. Appending the identity bounds each sign. -/
theorem column_signing (tu : A.IsTotallyUnimodular) (z : J → ℤ) :
    ∃ w : J → ℤ, (∀ l, w l % 2 = z l % 2) ∧ (∀ l, Small (w l)) ∧ ∀ i, Small ((A *ᵥ w) i) := by
  obtain ⟨w, hw, hs⟩ := signable tu.fromRows_one z
  rw [fromRows_mulVec,one_mulVec] at hs
  exact ⟨w, hw, fun l => hs (.inr l), fun k => hs (.inl k)⟩

end
end CongruencyTUProof

