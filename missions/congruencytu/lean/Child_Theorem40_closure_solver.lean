import Mathlib
import Definitions.Def_CongruencyTU_Machine
import Definitions.Def_CongruencyTU_Instance
import Definitions.Def_CongruencyTU_Network

open Matrix

namespace CongruencyTU

theorem Theorem40.closure_solver :
  ∀ m : ℕ, IsPrimePow m →
    DetSolves OInst.enc (fun P => P.enc.length)
      (fun Q => Q.m = m ∧
        (∀ a, Q.T a = 0 ∨ ∃ i j : Fin Q.n,
          Q.T a = Pi.single i 1 - Pi.single j 1 ∨ Q.T a = Pi.single i 1 ∨
            Q.T a = -Pi.single i 1) ∧
        ∀ x : Fin Q.n → ℤ, Q.T *ᵥ x ≤ Q.b → ∀ i, 0 ≤ x i ∧ x i ≤ 1)
      OInst.CorrectOut := by sorry

end CongruencyTU
