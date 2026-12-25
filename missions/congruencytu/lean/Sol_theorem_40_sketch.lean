import Mathlib
import Definitions.Def_CongruencyTU_Machine
import Definitions.Def_CongruencyTU_Instance
import Definitions.Def_CongruencyTU_Network
import Theorems.Thm_CongruencyTU_Theorem40_det_comp_call
import Theorems.Thm_CongruencyTU_Theorem40_reduce_to_closure
import Theorems.Thm_CongruencyTU_Theorem40_closure_solver

/-! # Sketch for `CongruencyTU.theorem_40`

`theorem_40 ⇐ det_comp_call ∧ reduce_to_closure ∧ closure_solver`: a transposed-network CCTU
instance is reduced (pre-processor), solved as a 0/1 difference-row ("closure") instance by the
NSZ19 solver, and the answer is mapped back (post-processor); the composition is the machine kit. -/

open Matrix
set_option autoImplicit false

namespace CongruencyTU.Theorem40Sketch

open CongruencyTU

/-- Every CCTU encoding is nonempty (it starts with `[k, n, m]`). -/
theorem enc_length_pos (P : OInst) : 1 ≤ P.enc.length := by
  simp only [OInst.enc, CInst.enc, List.length_append, List.length_cons, List.length_nil]
  omega

/-- A correct CCTU answer is at most one entry longer than the instance encoding. -/
theorem correctOut_length {Q : OInst} {o : List ℤ} (h : Q.CorrectOut o) :
    o.length ≤ Q.enc.length + 1 := by
  unfold OInst.CorrectOut OInst.SolvedOut at h
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨x, _, rfl⟩
  · simp only [List.length_singleton]; omega
  · simp only [List.length_singleton]; omega
  · simp only [OInst.enc, encVec, List.length_append, List.length_cons, List.length_ofFn]
    omega


end CongruencyTU.Theorem40Sketch

open CongruencyTU CongruencyTU.Theorem40Sketch

theorem solution :
    ∀ m : ℕ, IsPrimePow m →
      DetSolves OInst.enc (fun P => P.enc.length)
        (fun P => P.Valid ∧ P.m = m ∧ IsNetworkMatrix P.T.transpose) OInst.CorrectOut := by
  intro m hm
  obtain ⟨Link, hpre, hpost, r, hr⟩ := Theorem40.reduce_to_closure m hm
  refine Theorem40.det_comp_call OInst.enc _ OInst.CorrectOut OInst.enc _ OInst.CorrectOut Link
    (fun P _ => enc_length_pos P) (Theorem40.closure_solver m hm) hpre hpost
    ⟨Polynomial.X + r + 1, ?_⟩
  intro P Q hP hL hQ
  have hQr := hr P Q hP hL hQ
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  refine ⟨by omega, fun o ho => ?_⟩
  have := correctOut_length ho
  omega
