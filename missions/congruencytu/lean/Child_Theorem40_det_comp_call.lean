import Mathlib
import Definitions.Def_CongruencyTU_Machine
import Definitions.Def_CongruencyTU_Instance
import Definitions.Def_CongruencyTU_Network

open Matrix

namespace CongruencyTU

theorem Theorem40.det_comp_call :
  ∀ {α β : Type} (encA : α → List ℤ) (DomA : α → Prop) (GoodA : α → List ℤ → Prop)
    (encB : β → List ℤ) (DomB : β → Prop) (GoodB : β → List ℤ → Prop) (Link : α → β → Prop),
    (∀ a, DomA a → 1 ≤ (encA a).length) →
    DetSolves encB (fun b => (encB b).length) DomB GoodB →
    DetSolves encA (fun a => (encA a).length) DomA
      (fun a out => ∃ b, Link a b ∧ DomB b ∧ out = encB b) →
    DetSolves (fun ao : α × List ℤ => pack [encA ao.1, ao.2])
      (fun ao => (pack [encA ao.1, ao.2]).length)
      (fun ao => DomA ao.1 ∧ ∃ b, Link ao.1 b ∧ DomB b ∧ GoodB b ao.2)
      (fun ao out => GoodA ao.1 out) →
    (∃ r : Polynomial ℕ, ∀ a b, DomA a → Link a b → DomB b →
      (encB b).length ≤ r.eval (encA a).length ∧
      ∀ o, GoodB b o → o.length ≤ r.eval (encB b).length) →
    DetSolves encA (fun a => (encA a).length) DomA GoodA := by sorry

end CongruencyTU
