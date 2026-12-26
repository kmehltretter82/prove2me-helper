import Mathlib
import Definitions.Def_CongruencyTU_Machine
import Definitions.Def_CongruencyTU_Instance
import Definitions.Def_CongruencyTU_Network

open Matrix

namespace CongruencyTU

theorem Theorem40.reduce_to_closure :
  ∀ m : ℕ, IsPrimePow m → ∃ Link : OInst → OInst → Prop,
    DetSolves OInst.enc (fun P => P.enc.length)
      (fun P => P.Valid ∧ P.m = m ∧ IsNetworkMatrix P.T.transpose)
      (fun P out => ∃ Q, Link P Q ∧
        (Q.m = m ∧
          (∀ a, Q.T a = 0 ∨ ∃ i j : Fin Q.n,
            Q.T a = Pi.single i 1 - Pi.single j 1 ∨ Q.T a = Pi.single i 1 ∨
              Q.T a = -Pi.single i 1) ∧
          ∀ x : Fin Q.n → ℤ, Q.T *ᵥ x ≤ Q.b → ∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
        out = Q.enc) ∧
    DetSolves (fun PO : OInst × List ℤ => pack [PO.1.enc, PO.2])
      (fun PO => (pack [PO.1.enc, PO.2]).length)
      (fun PO => (PO.1.Valid ∧ PO.1.m = m ∧ IsNetworkMatrix PO.1.T.transpose) ∧
        ∃ Q, Link PO.1 Q ∧
          (Q.m = m ∧
            (∀ a, Q.T a = 0 ∨ ∃ i j : Fin Q.n,
              Q.T a = Pi.single i 1 - Pi.single j 1 ∨ Q.T a = Pi.single i 1 ∨
                Q.T a = -Pi.single i 1) ∧
            ∀ x : Fin Q.n → ℤ, Q.T *ᵥ x ≤ Q.b → ∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
          Q.CorrectOut PO.2)
      (fun PO out => PO.1.CorrectOut out) ∧
    ∃ r : Polynomial ℕ, ∀ P Q : OInst,
      (P.Valid ∧ P.m = m ∧ IsNetworkMatrix P.T.transpose) → Link P Q →
      (Q.m = m ∧
        (∀ a, Q.T a = 0 ∨ ∃ i j : Fin Q.n,
          Q.T a = Pi.single i 1 - Pi.single j 1 ∨ Q.T a = Pi.single i 1 ∨
            Q.T a = -Pi.single i 1) ∧
        ∀ x : Fin Q.n → ℤ, Q.T *ᵥ x ≤ Q.b → ∀ i, 0 ≤ x i ∧ x i ≤ 1) →
      Q.enc.length ≤ r.eval P.enc.length := by sorry

end CongruencyTU
