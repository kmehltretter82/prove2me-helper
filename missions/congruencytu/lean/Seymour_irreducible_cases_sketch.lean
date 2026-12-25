import Mathlib
import Definitions.Def_CongruencyTU_PivotMinor
import Definitions.Def_CongruencyTU_Seymour
import Theorems.Thm_CongruencyTU_Seymour_small_separation_large
import Theorems.Thm_CongruencyTU_Seymour_case2_of_r10_pivot_minor
import Theorems.Thm_CongruencyTU_Seymour_r10_splitter
import Theorems.Thm_CongruencyTU_Seymour_r12_three_separation
import Theorems.Thm_CongruencyTU_Seymour_graphic_or_cographic

open CongruencyTU

theorem solution :
    ∀ {k n : ℕ} (C : Matrix (Fin k) (Fin n) ℤ), C.IsTotallyUnimodular →
      (∀ c', ¬ DelStep C (Finset.univ, Finset.univ) c') →
      SeymourCase1 C ∨ SeymourCase2 C ∨
      ∃ (I : Finset (Fin k)) (J : Finset (Fin n)),
        4 ≤ I.card + J.card ∧ 4 ≤ Iᶜ.card + Jᶜ.card ∧
        ((C.submatrix (fun i : {i // i ∈ I} => i.1) (fun j : {j // j ∉ J} => j.1)).map
            (Int.cast : ℤ → ℚ)).rank +
        ((C.submatrix (fun i : {i // i ∉ I} => i.1) (fun j : {j // j ∈ J} => j.1)).map
            (Int.cast : ℤ → ℚ)).rank ≤ 2 := by
  intro k n C hC hirr
  by_cases h3 : IsThreeConnected C
  · by_cases h10 : HasPivotMinor C baseR10
    · obtain ⟨rfl, rfl⟩ := Seymour.r10_splitter C hC h3 h10
      exact Or.inr (Or.inl (Seymour.case2_of_r10_pivot_minor C h10))
    · by_cases h12 : HasPivotMinor C signedR12
      · exact Or.inr (Or.inr (Seymour.r12_three_separation C hC h3 h12))
      · exact Or.inl (Seymour.graphic_or_cographic C hC h3 h10 h12)
  · unfold IsThreeConnected at h3
    push Not at h3
    obtain ⟨I, J, h1, h2, hlt⟩ := h3
    have hle : connectivity C I J ≤ 1 := by omega
    obtain ⟨a, b⟩ := Seymour.small_separation_large C hC hirr I J h1 h2 hle
    exact Or.inr (Or.inr ⟨I, J, a, b, le_trans hle (by norm_num)⟩)
