import Definitions.Def_CongruencyTU_Machine
import Definitions.Def_CongruencyTU_Instance
import Definitions.Def_CongruencyTU_Network
import Definitions.Def_CongruencyTU_Appendable

/-! # M12 blueprint: `CongruencyTU.theorem_40` (transposed network matrices)

NOT COMPILED (written 2026-12-25 without running Lean; see notes/M12_theorem40_blueprint.md).

Child statements as `def … : Prop`. Every child uses only platform definitions
(`DetSolves`, `DetRunOK`, `detOut`, `pack`, `encMat`, `OInst`, `IsNetworkMatrix`, `treeGraph`,
`pathSign`, `IsTUAppendable`) and Mathlib, so each can be uploaded verbatim as a platform child.

Top level (the sketch to upload):
* `DetCompCall`     — machine kit: pre-process, one solver call, post-process
                       (sizes are the true encoding lengths, so `Ram.Pipe.seqP/catP` apply).
* `ReduceToClosure` — Obs. 34 + Lemma 42 + Lemma 46 (+ Theorem 11) + Lemma 48: strongly
                       polynomial reduction of transposed-network CCTU to 0/1 difference-row
                       ("closure") CCTU.
* `ClosureSolver`   — Theorem 47 (NSZ19) for modular objectives on ring families.
* `theorem_40_of_children` — the short reduction.

Second level (children of `ReduceToClosure`, not used below): `TUSolver`, `NetworkRealize`,
`NetworkTU`, `CostProximity`, `TreePotential`. -/

open Matrix
set_option autoImplicit false

namespace CongruencyTU.M12

open CongruencyTU

/-- The canonical statement (verbatim from canonical_snapshot/live-2026-12-22). -/
def Stmt40 : Prop :=
  ∀ m : ℕ, IsPrimePow m →
    DetSolves OInst.enc (fun P => P.enc.length)
      (fun P => P.Valid ∧ P.m = m ∧ IsNetworkMatrix P.T.transpose) OInst.CorrectOut

/-! ## Top-level children -/

/-- **Kit (machine composition).** A pre-processor that maps every instance `a` to the encoding
of an instance `b` (with `Link a b`), a solver for the `b`'s, and a post-processor that reads
`pack [enc a, answer]` give a solver for the `a`'s. All sizes are true encoding lengths. The
intermediate encoding is polynomial in `|enc a|`, the solver's answer polynomial in `|enc b|`.
Proof plan: `seqP (catP wrapP (seqP (seqP Pre Solver) wrapP')) Post` with `Ram.Pipe.seqP_spec`,
`Ram.Pipe.catP_spec`, `Gen.genP_spec wrapG` (as in `Ram.M09Stage.wrapTruncP_spec`). -/
def DetCompCall : Prop :=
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
    DetSolves encA (fun a => (encA a).length) DomA GoodA

/-- **Closure solver (Theorem 47, NSZ19, modular case).** CCTU instances whose rows are `0`,
`eᵢ − eⱼ`, `eᵢ` or `−eᵢ` and whose relaxation lies in `{0,1}ⁿ` are exactly congruency-constrained
minimization of a modular function over a ring family. Deterministic strongly polynomial for a
constant prime power modulus. -/
def ClosureSolver : Prop :=
  ∀ m : ℕ, IsPrimePow m →
    DetSolves OInst.enc (fun P => P.enc.length)
      (fun Q => Q.m = m ∧
        (∀ a, Q.T a = 0 ∨ ∃ i j : Fin Q.n,
          Q.T a = Pi.single i 1 - Pi.single j 1 ∨ Q.T a = Pi.single i 1 ∨
            Q.T a = -Pi.single i 1) ∧
        ∀ x : Fin Q.n → ℤ, Q.T *ᵥ x ≤ Q.b → ∀ i, 0 ≤ x i ∧ x i ≤ 1)
      OInst.CorrectOut

/-- **Reduction (Obs. 34 + Lemma 42 + Lemma 46 + Lemma 48).** For every prime power `m` there is
a relation `Link` and a deterministic pre-processor mapping each transposed-network instance `P`
to a closure instance `Q` (`Link P Q`), and a post-processor turning a correct answer for `Q`
into a correct answer for `P`; `|enc Q|` is polynomial in `|enc P|`. -/
def ReduceToClosure : Prop :=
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
      Q.enc.length ≤ r.eval P.enc.length

/-! ## Second-level children (for a later sketch of `ReduceToClosure`) -/

/-- **TU integer LP (Tardos), the case `m = 1` of CCTU**: infeasible / unbounded / an integral
minimizer of the relaxation. Used for the normalization (Observation 34). -/
def TUSolver : Prop :=
  DetSolves OInst.enc (fun P => P.enc.length) (fun P => P.Valid ∧ P.m = 1) OInst.CorrectOut

/-- **Lemma 32: realize a network matrix** (find a tree and arcs as in Definition 31). -/
def NetworkRealize : Prop :=
  ∃ (P : Program) (p q : Polynomial ℕ), ∀ (k n : ℕ) (M : Matrix (Fin k) (Fin n) ℤ),
    IsNetworkMatrix M →
    DetRunOK P ([(k : ℤ), (n : ℤ)] ++ encMat M) p q ∧
    ∃ (tree : Fin k → Fin (k + 1) × Fin (k + 1)) (arc : Fin n → Fin (k + 1) × Fin (k + 1)),
      (treeGraph tree).IsTree ∧ (∀ u, (tree u).1 ≠ (tree u).2) ∧
      Function.Injective (fun u => s((tree u).1, (tree u).2)) ∧
      (∀ u a, M u a = pathSign (treeGraph tree) (tree u) (arc a).1 (arc a).2) ∧
      detOut P ([(k : ℤ), (n : ℤ)] ++ encMat M) p =
        (List.ofFn fun u => [(((tree u).1 : ℕ) : ℤ), (((tree u).2 : ℕ) : ℤ)]).flatten ++
          (List.ofFn fun a => [(((arc a).1 : ℕ) : ℤ), (((arc a).2 : ℕ) : ℤ)]).flatten

/-- **Network matrices are TU** (Schrijver Thm 19.3). Gives the TU-appendability of the path rows
`t_vw` in Lemma 46: appending `t_vw` to `T` appends the arc `(v, w)` to the network `Tᵀ`. -/
def NetworkTU : Prop :=
  ∀ {k n : ℕ} (M : Matrix (Fin k) (Fin n) ℤ), IsNetworkMatrix M → M.IsTotallyUnimodular

/-- **Theorem 11, one residue, with cost control** (= `M13.cost_proximity` with its two spec
hypotheses discharged by the proved Lemmas 7 and 8). -/
def CostProximity : Prop :=
  ∀ {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ) (b : Fin k → ℤ), T.IsTotallyUnimodular →
    ∀ {m : ℕ}, 0 < m → ∀ (γ c : Fin n → ℤ) (r : ℤ) (x0 y : Fin n → ℤ), T *ᵥ x0 ≤ b →
      (∀ x, T *ᵥ x ≤ b → c ⬝ᵥ x0 ≤ c ⬝ᵥ x) → T *ᵥ y ≤ b → γ ⬝ᵥ y ≡ r [ZMOD (m : ℤ)] →
      ∃ z, T *ᵥ z ≤ b ∧ γ ⬝ᵥ z ≡ r [ZMOD (m : ℤ)] ∧ c ⬝ᵥ z ≤ c ⬝ᵥ y ∧
        ∀ d, IsTUAppendable T d → |d ⬝ᵥ z - d ⬝ᵥ x0| ≤ ((m - 1 : ℕ) : ℤ)

/-- **Lemma 42 in potential form.** Along the tree path from `v` to `w`, tree-arc differences
telescope; every `x ∈ ℤ^U` is the difference vector of a potential with `p 0 = 0`. -/
def TreePotential : Prop :=
  ∀ (k : ℕ) (tree : Fin k → Fin (k + 1) × Fin (k + 1)), (treeGraph tree).IsTree →
    (∀ u, (tree u).1 ≠ (tree u).2) → Function.Injective (fun u => s((tree u).1, (tree u).2)) →
    (∀ (p : Fin (k + 1) → ℤ) (v w : Fin (k + 1)),
      ∑ u, pathSign (treeGraph tree) (tree u) v w * (p (tree u).1 - p (tree u).2) = p v - p w) ∧
    ∀ x : Fin k → ℤ, ∃ p : Fin (k + 1) → ℤ, p 0 = 0 ∧ ∀ u, x u = p (tree u).1 - p (tree u).2

/-! ## The top-level reduction -/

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

/-- `theorem_40 ⇐ DetCompCall ∧ ReduceToClosure ∧ ClosureSolver`. -/
theorem theorem_40_of_children (hK : DetCompCall) (hR : ReduceToClosure)
    (hC : ClosureSolver) : Stmt40 := by
  intro m hm
  obtain ⟨Link, hpre, hpost, r, hr⟩ := hR m hm
  refine hK OInst.enc _ OInst.CorrectOut OInst.enc _ OInst.CorrectOut Link
    (fun P _ => enc_length_pos P) (hC m hm) hpre hpost ⟨Polynomial.X + r + 1, ?_⟩
  intro P Q hP hL hQ
  have hQr := hr P Q hP hL hQ
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  refine ⟨by omega, fun o ho => ?_⟩
  have := correctOut_length ho
  omega

end CongruencyTU.M12
