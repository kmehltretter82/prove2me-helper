import Mathlib
import Definitions.Def_CongruencyTU_Seymour
import Definitions.Def_CongruencyTU_Core

namespace CongruencyTU

theorem Seymour.irreducible_cases :
    ∀ {k n : ℕ} (C : Matrix (Fin k) (Fin n) ℤ), C.IsTotallyUnimodular →
      (∀ c', ¬ DelStep C (Finset.univ, Finset.univ) c') →
      SeymourCase1 C ∨ SeymourCase2 C ∨
      ∃ (I : Finset (Fin k)) (J : Finset (Fin n)),
        4 ≤ I.card + J.card ∧ 4 ≤ Iᶜ.card + Jᶜ.card ∧
        ((C.submatrix (fun i : {i // i ∈ I} => i.1) (fun j : {j // j ∉ J} => j.1)).map
            (Int.cast : ℤ → ℚ)).rank +
        ((C.submatrix (fun i : {i // i ∉ I} => i.1) (fun j : {j // j ∈ J} => j.1)).map
            (Int.cast : ℤ → ℚ)).rank ≤ 2 := by sorry

end CongruencyTU
