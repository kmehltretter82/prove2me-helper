import Proofs.M09_Family
import Proofs.M09_Window
import Proofs.M09_Swap

/-! # M09_Alg (theorem_22), part 1: the list-level algorithm with a fixed solver-call schedule

Contract: `notes/M09_alg_interface.md`.
* `Sys`, `Sys.enc`: the input format `[k, n] ++ encMat T ++ encVec b ++ encVec c` of FEAS and ROW.
* `FeasSpec`, `RowSpec`, `M06Spec`: the solver specs, stated for function parameters.
* `build G ans o i`: the input of call `i` (23 calls; `kindOf i` names the solver).
  `runSched` runs the calls; `Dat` holds the decoded outputs; `Dat.out` is the round function.
* `f22`: the round function; `pt22`: the solution transformer. Both swap `A` and `B` when `nA < nB`. -/

open Matrix CongruencyTU CongruencyTU.M03 CongruencyTU.M09
set_option autoImplicit false

namespace CongruencyTU.M09A

/-! ## Systems, specs, parsing -/

/-- A linear system `T x ≤ b` with an objective `c` (ignored by FEAS). -/
structure Sys where
  k : ℕ
  n : ℕ
  T : Matrix (Fin k) (Fin n) ℤ
  b : Fin k → ℤ
  c : Fin n → ℤ

/-- Input format of FEAS and ROW. -/
def Sys.enc (s : Sys) : List ℤ :=
  [(s.k : ℤ), (s.n : ℤ)] ++ encMat s.T ++ encVec s.b ++ encVec s.c

/-- Output spec of FEAS (`M09F.FeasSolver`, public `M05.feasSolver_of_rowSolver`). -/
def FeasSpec (feas : List ℤ → List ℤ) : Prop :=
  ∀ s : Sys, s.T.IsTotallyUnimodular →
    (∃ x, s.T *ᵥ x ≤ s.b ∧ feas s.enc = 2 :: encVec x) ∨
    ((¬ ∃ z, s.T *ᵥ z ≤ s.b) ∧ feas s.enc = [0])

/-- Output spec of ROW (`M03P.RowSolver`). -/
def RowSpec (row : List ℤ → List ℤ) : Prop :=
  ∀ s : Sys, s.T.IsTotallyUnimodular → (∃ z, s.T *ᵥ z ≤ s.b) → (s.c = 0 ∨ ∃ i, s.T i = -s.c) →
    ∃ x, s.T *ᵥ x ≤ s.b ∧ (∀ z, s.T *ᵥ z ≤ s.b → s.c ⬝ᵥ x ≤ s.c ⬝ᵥ z) ∧
      ∃ tail, row s.enc = 2 :: (encVec x ++ tail)

/-- Output spec of the M06 program (`M06P.lemma_21_total`), only under lemma_21's preconditions. -/
def M06Spec (m06 : List ℤ → List ℤ) : Prop :=
  ∀ (F : Form1) (ℓ u : Fin 3 → ℤ), F.Valid → F.Feasible → F.m.Prime → F.m - 2 ≤ F.R.card →
    F.Lemma16Bounds ℓ u →
    ∃ (ℓ' u' : Fin 3 → ℤ) (r₀ r₁ r₂ : ℤ),
      m06 (F.enc ++ encVec ℓ ++ encVec u ++ F.patternTable ℓ u) =
          encVec ℓ' ++ encVec u' ++ [r₀, r₁, r₂] ∧
        F.IsSubPattern ℓ u (hexagon ℓ' u') (linPat F.m r₀ r₁ r₂) ∧
        ((∃ α β : ℤ, (α, β) ∈ F.narrowed ℓ u ∧ (F.pattern (α, β)).card = 1 ∧
            ∀ xA, F.RelA α β xA → ∃ xB, F.RelB α β xB ∧ F.IsSol xA xB) ∨
         (∃ xA xB, F.IsSol xA xB ∧ (F.f ⬝ᵥ xB, F.h ⬝ᵥ xA) ∈ F.narrowed ℓ u ∧
            2 ≤ (F.pattern (F.f ⬝ᵥ xB, F.h ⬝ᵥ xA)).card) ∨
         (∃ xA xB, F.IsSol xA xB ∧ (F.f ⬝ᵥ xB, F.h ⬝ᵥ xA) ∈ hexagon ℓ' u' ∧
            linPat F.m r₀ r₁ r₂ (F.f ⬝ᵥ xB, F.h ⬝ᵥ xA) =
              {((F.γB ⬝ᵥ xB) % (F.m : ℤ)).toNat}))

/-- A valid FEAS input (dummy-safety target). -/
def FeasIn (J : List ℤ) : Prop := ∃ s : Sys, s.T.IsTotallyUnimodular ∧ J = s.enc

/-- A valid ROW input (dummy-safety target). -/
def RowIn (J : List ℤ) : Prop :=
  ∃ s : Sys, s.T.IsTotallyUnimodular ∧ (∃ z, s.T *ᵥ z ≤ s.b) ∧ (s.c = 0 ∨ ∃ i, s.T i = -s.c) ∧
    J = s.enc

/-- The three solvers, as functions on lists. -/
structure Solvers where
  feas : List ℤ → List ℤ
  row : List ℤ → List ℤ
  m06 : List ℤ → List ℤ

/-- Solver of call kind `0` (FEAS), `1` (ROW), `2` (M06). -/
def Solvers.call (S : Solvers) (kd : ℕ) : List ℤ → List ℤ :=
  if kd = 0 then S.feas else if kd = 1 then S.row else S.m06

/-- A vector from a solver output: skip the tag, read entries, default `0`. -/
def pv (n : ℕ) (o : List ℤ) : Fin n → ℤ := fun j => o.getD (j.val + 1) 0

/-- A vector from an untagged list. -/
def pv0 (n : ℕ) (o : List ℤ) : Fin n → ℤ := fun j => o.getD j.val 0

theorem pv0_encVec_append {n : ℕ} (x : Fin n → ℤ) (t : List ℤ) : pv0 n (encVec x ++ t) = x := by
  funext j
  simp only [pv0, encVec]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp), List.getElem?_ofFn]
  simp

theorem pv0_encVec {n : ℕ} (x : Fin n → ℤ) : pv0 n (encVec x) = x := by
  simpa using pv0_encVec_append x []

theorem pv_cons {n : ℕ} (a : ℤ) (o : List ℤ) : pv n (a :: o) = pv0 n o := by
  funext j; simp [pv, pv0]

theorem pv_encVec_append {n : ℕ} (a : ℤ) (x : Fin n → ℤ) (t : List ℤ) :
    pv n (a :: (encVec x ++ t)) = x := by
  rw [pv_cons, pv0_encVec_append]

theorem pv_encVec {n : ℕ} (a : ℤ) (x : Fin n → ℤ) : pv n (a :: encVec x) = x := by
  rw [pv_cons, pv0_encVec]

/-- Computable check `T x ≤ b`. -/
def leB {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ) (b : Fin k → ℤ) (x : Fin n → ℤ) : Bool :=
  decide (∀ i, (T *ᵥ x) i ≤ b i)

theorem leB_iff {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ) (b : Fin k → ℤ) (x : Fin n → ℤ) :
    leB T b x = true ↔ T *ᵥ x ≤ b := by
  simp only [leB, decide_eq_true_eq]; rfl

/-- The dummy ROW/FEAS input: `0 · x ≤ 0` in one variable, objective `0`. -/
def dumSys : Sys := ⟨1, 1, 0, 0, 0⟩

/-- `s` if `x` is a relaxation point of `s`, else the dummy. -/
def guard (s : Sys) (x : Fin s.n → ℤ) : Sys := if leB s.T s.b x then s else dumSys

/-- Computable hexagon membership. -/
def inHex (ℓ u : Fin 3 → ℤ) (p : ℤ × ℤ) : Bool :=
  decide (ℓ 0 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ u 0 ∧ ℓ 1 ≤ p.1 ∧ p.1 ≤ u 1 ∧ ℓ 2 ≤ p.2 ∧ p.2 ≤ u 2)

theorem inHex_iff (ℓ u : Fin 3 → ℤ) (p : ℤ × ℤ) : inHex ℓ u p = true ↔ p ∈ hexagon ℓ u := by
  simp only [inHex, decide_eq_true_eq]; rfl

/-! ## Packing -/

/-- Inverse of `pack`, by fuel. -/
def unpackF : ℕ → List ℤ → List (List ℤ)
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, n :: rest => rest.take n.toNat :: unpackF f (rest.drop n.toNat)

/-- Inverse of `pack`. -/
def unpack (l : List ℤ) : List (List ℤ) := unpackF l.length l

theorem unpackF_pack (Ls : List (List ℤ)) (f : ℕ) (hf : Ls.length ≤ f) :
    unpackF f (pack Ls) = Ls := by
  induction Ls generalizing f with
  | nil => cases f <;> simp [pack, unpackF]
  | cons l Ls ih =>
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    simp only [pack, List.cons_append, unpackF, Int.toNat_natCast, List.take_left',
      List.drop_left']
    rw [ih f (by simp at hf; omega)]

theorem length_le_pack (Ls : List (List ℤ)) : Ls.length ≤ (pack Ls).length := by
  induction Ls with
  | nil => simp [pack]
  | cons l Ls ih => simp only [pack, List.cons_append, List.length_cons, List.length_append]; omega

theorem unpack_pack (Ls : List (List ℤ)) : unpack (pack Ls) = Ls :=
  unpackF_pack Ls _ (length_le_pack Ls)

/-! ## Residue targets (as M15 `targets`) -/

/-- Two omissions distinct from `a` (for `m ≥ 3`). -/
def omit2 (a : ℕ) : ℕ × ℕ := if a = 0 then (1, 2) else if a = 1 then (0, 2) else (0, 1)

/-- Round-1 target `s` after the initial residue `a` (`K = 1`: one target; `K = 2`: two). -/
def tgt (m K a s : ℕ) : Finset ℕ :=
  if K = 1 then (Finset.range m).erase a
  else if s = 0 then ((Finset.range m).erase a).erase (omit2 a).1
  else ((Finset.range m).erase a).erase (omit2 a).2

/-- Round-2 target after two residues `a`, `v`. -/
def tgt3 (m a v : ℕ) : Finset ℕ := ((Finset.range m).erase a).erase v

/-! ## The calls for a Form1 `G` (the swapped instance when `nA < nB`) -/

section G
variable (G : Form1)

/-- `K = m - |R|`. -/
def KK : ℕ := G.m - G.R.card

/-- Call 0: the relaxation of `G.toRInst`. -/
noncomputable def sys0 : Sys := ⟨G.toRInst.k, G.toRInst.n, G.toRInst.T, G.toRInst.b, 0⟩

/-- Round 1 of the windows: minimize `α` with the cut `−α ≤ K − α·x0`. -/
noncomputable def cut1 (x0 : Fin (G.nA + G.nB) → ℤ) : Sys :=
  ⟨G.toRInst.k + 1, G.toRInst.n, cutMat G.toRInst.T (dα G),
    cutRhs G.toRInst.b (width G.toRInst - dα G ⬝ᵥ x0), dα G⟩

/-- Round 2: minimize `β` over the `α`-window `Q1 G l1`. -/
noncomputable def cut2 (l1 : ℤ) (x : Fin (G.nA + G.nB) → ℤ) : Sys :=
  ⟨(Q1 G l1).k + 1, (Q1 G l1).n, cutMat (Q1 G l1).T (dβ G),
    cutRhs (Q1 G l1).b (width G.toRInst - dβ G ⬝ᵥ x), dβ G⟩

/-- Round 3: minimize `α + β` over the `β`-window `Q2 G l1 l2`. -/
noncomputable def cut3 (l1 l2 : ℤ) (x : Fin (G.nA + G.nB) → ℤ) : Sys :=
  ⟨(Q2 G l1 l2).k + 1, (Q2 G l1 l2).n, cutMat (Q2 G l1 l2).T (dαβ G),
    cutRhs (Q2 G l1 l2).b (width G.toRInst - dαβ G ⬝ᵥ x), dαβ G⟩

/-- Relaxation point / minimizer parsed from a solver output. -/
def px (o : List ℤ) : Fin (G.nA + G.nB) → ℤ := pv (G.nA + G.nB) o

def l1v (o1 : List ℤ) : ℤ := dα G ⬝ᵥ px G o1
def l2v (o2 : List ℤ) : ℤ := dβ G ⬝ᵥ px G o2
def l0v (o3 : List ℤ) : ℤ := dαβ G ⬝ᵥ px G o3

/-- Calls 1–3 (guarded by the runtime check of the previous point). -/
noncomputable def win1In (o0 : List ℤ) : Sys := guard (cut1 G (px G o0)) (px G o0)
noncomputable def win2In (o1 : List ℤ) : Sys := guard (cut2 G (l1v G o1) (px G o1)) (px G o1)
noncomputable def win3In (o1 o2 : List ℤ) : Sys :=
  guard (cut3 G (l1v G o1) (l2v G o2) (px G o2)) (px G o2)

/-- Lower window bounds `(α + β, α, β)`. -/
def ℓv (o1 o2 o3 : List ℤ) : Fin 3 → ℤ := ![l0v G o3, l1v G o1, l2v G o2]

/-- Upper bounds `ℓ + K`. -/
def uOf (ℓ : Fin 3 → ℤ) : Fin 3 → ℤ := fun i => ℓ i + (KK G : ℤ)

/-- Number of scanned points. -/
def Hn (ℓ u : Fin 3 → ℤ) : ℕ := if 0 < G.R.card then min 9 (hexPoints ℓ u).length else 0

/-- Virtual point `j`. -/
def hp (ℓ u : Fin 3 → ℤ) (j : ℕ) : ℤ × ℤ := (hexPoints ℓ u).getD j (0, 0)

/-- Calls 4–12: the A-side relaxation at `p` (`[h; −h; A] ≤ [β; −β; bA − αe]`). -/
def sideA (p : ℤ × ℤ) : Sys := ⟨G.kA + 2, G.nA, (queryA G p ∅).T, (queryA G p ∅).b, 0⟩

/-- Calls 13–21: the B-side relaxation at `p` (`[f; −f; B] ≤ [α; −α; bB − βg]`). -/
def sideB (p : ℤ × ℤ) : Sys := ⟨G.kB + 2, G.nB, (queryB G p ∅).T, (queryB G p ∅).b, 0⟩

def relA? (p : ℤ × ℤ) (x : Fin G.nA → ℤ) : Bool := leB (queryA G p ∅).T (queryA G p ∅).b x
def relB? (p : ℤ × ℤ) (x : Fin G.nB → ℤ) : Bool := leB (queryB G p ∅).T (queryB G p ∅).b x

/-- Residue of a B-witness. -/
def resB (x : Fin G.nB → ℤ) : ℕ := ((G.γB ⬝ᵥ x) % (G.m : ℤ)).toNat

/-- A verified oracle answer to the B-query at `p` with targets `S`. -/
def vfy (p : ℤ × ℤ) (S : Finset ℕ) (o : List ℤ) : Option (ℕ × (Fin G.nB → ℤ)) :=
  if relB? G p (pv G.nB o) = true ∧ resB G (pv G.nB o) ∈ S then
    some (resB G (pv G.nB o), pv G.nB o) else none

/-- Computable check of `G.IsSol`. -/
def solB (xA : Fin G.nA → ℤ) (xB : Fin G.nB → ℤ) : Bool :=
  decide ((∀ i, (G.A *ᵥ xA + (G.f ⬝ᵥ xB) • G.e) i ≤ G.bA i) ∧
    (∀ i, ((G.h ⬝ᵥ xA) • G.g + G.B *ᵥ xB) i ≤ G.bB i) ∧
    ((G.γA ⬝ᵥ xA + G.γB ⬝ᵥ xB) % (G.m : ℤ)).toNat ∈ G.R)

/-- A solution of `G` as a solution list of the original `F.toRInst` (`sw`: blocks swapped). -/
def catSol (sw : Bool) (xA : Fin G.nA → ℤ) (xB : Fin G.nB → ℤ) : List ℤ :=
  if sw then encVec xB ++ encVec xA else encVec xA ++ encVec xB

end G

/-! ## The decoded state of one round -/

/-- Decoded outputs: windows `ℓ`, side outputs `oA j`, `oB j` (`j < 9`), the M06 output, and the
oracle answers. -/
structure Dat (G : Form1) where
  ℓ : Fin 3 → ℤ
  oA : ℕ → List ℤ
  oB : ℕ → List ℤ
  o22 : List ℤ
  ans : List (List ℤ)

namespace Dat
variable {G : Form1} (D : Dat G)

def u : Fin 3 → ℤ := uOf G D.ℓ
def H : ℕ := Hn G D.ℓ D.u
def p (j : ℕ) : ℤ × ℤ := hp D.ℓ D.u j
def xA (j : ℕ) : Fin G.nA → ℤ := pv G.nA (D.oA j)
def xB (j : ℕ) : Fin G.nB → ℤ := pv G.nB (D.oB j)
def hasA (j : ℕ) : Bool := relA? G (D.p j) (D.xA j)
def hasB (j : ℕ) : Bool := relB? G (D.p j) (D.xB j)

/-- Point `j` is scanned and lies in `Π_narrowed`. -/
def act (j : ℕ) : Prop := j < D.H ∧ D.hasA j = true ∧ D.hasB j = true

instance (j : ℕ) : Decidable (D.act j) := by unfold act; infer_instance

/-- Initial residue at `j`. -/
def a (j : ℕ) : ℕ := if D.hasB j then resB G (D.xB j) else 0
def tg (j s : ℕ) : Finset ℕ := tgt G.m (KK G) (D.a j) s

/-- The answer in slot `t` (`[0]` if missing). -/
def ansAt (t : ℕ) : List ℤ := D.ans.getD t [0]

/-- Round-1 answers at `j`: slots `K j + s`. -/
def r1 (j s : ℕ) : Option (ℕ × (Fin G.nB → ℤ)) := vfy G (D.p j) (D.tg j s) (D.ansAt (KK G * j + s))
def pr (j : ℕ) : Option (ℕ × (Fin G.nB → ℤ)) := (List.range (KK G)).findSome? (D.r1 j)
def S3 (j : ℕ) : Finset ℕ :=
  match D.pr j with
  | some v => tgt3 G.m (D.a j) v.1
  | none => D.tg j 0
/-- Round-2 answer at `j`: slot `K H + j`. -/
def r2 (j : ℕ) : Option (ℕ × (Fin G.nB → ℤ)) := vfy G (D.p j) (D.S3 j) (D.ansAt (KK G * D.H + j))

/-- All B-witnesses found at `j`. -/
def found (j : ℕ) : List (ℕ × (Fin G.nB → ℤ)) :=
  if D.hasB j then
    (D.a j, D.xB j) ::
      (match D.pr j with
       | none => []
       | some v => v :: (if KK G = 2 then (D.r2 j).toList else []))
  else []

/-- Found residues at `j`. -/
def S (j : ℕ) : Finset ℕ := ((D.found j).map Prod.fst).toFinset

/-- Number of oracle queries. -/
def NQ : ℕ := KK G * D.H + (if KK G = 2 then D.H else 0)

/-- Point and targets of query slot `t`. -/
def qS (t : ℕ) : ℕ × Finset ℕ :=
  if t < KK G * D.H then (t / KK G, D.tg (t / KK G) (t % KK G))
  else (t - KK G * D.H, D.S3 (t - KK G * D.H))

/-- Query `t`. -/
def query (t : ℕ) : List ℤ := (queryB G (D.p (D.qS t).1) (D.qS t).2).enc

/-- Pattern-table entry at `q`. -/
def entry (q : ℤ × ℤ) : List ℤ :=
  if inHex D.ℓ D.u q = true ∧ D.act ((hexPoints D.ℓ D.u).idxOf q) then
    1 :: encRes (D.S ((hexPoints D.ℓ D.u).idxOf q)) else [0]

/-- The pattern table (layout of `Form1.patternTable`). -/
def table : List ℤ :=
  pack ((List.range (KK G + 1)).flatMap fun a =>
    (List.range (KK G + 1)).map fun b => D.entry (D.ℓ 1 + a, D.ℓ 2 + b))

/-- Input of call 22 (M06). -/
def m06In : List ℤ := G.enc ++ encVec D.ℓ ++ encVec D.u ++ D.table

/-- Candidate solution pairs. -/
def pairs : List ((Fin G.nA → ℤ) × (Fin G.nB → ℤ)) :=
  (List.range D.H).flatMap fun j => if D.act j then (D.found j).map fun w => (D.xA j, w.2) else []

def fam2 : List RInst :=
  (List.range D.H).filterMap fun j =>
    if D.act j ∧ 2 ≤ (D.S j).card ∧ G.R.card + 1 ≤ (diffRes G.m G.R (D.S j)).card then
      some (fam2Inst G (D.p j) (D.S j)) else none

/-- Parsed M06 output. -/
def ℓ' : Fin 3 → ℤ := fun i => D.o22.getD i.val 0
def u' : Fin 3 → ℤ := fun i => D.o22.getD (3 + i.val) 0
def rr (t : ℕ) : ℤ := D.o22.getD (6 + t) 0
def ℓ2 : Fin 3 → ℤ := fun i => max (D.ℓ i) (D.ℓ' i)
def u2 : Fin 3 → ℤ := fun i => min (D.u i) (D.u' i)

/-- Verification of the M06 output on the (finite) domain `hexagon ℓ2 u2`. -/
def ok : Prop :=
  ∀ j < D.H, inHex D.ℓ2 D.u2 (D.p j) = true →
    D.act j ∧ linVal G.m (D.rr 0) (D.rr 1) (D.rr 2) (D.p j) ∈ D.S j

instance : Decidable D.ok := by unfold ok; infer_instance

def fam1 : List RInst := if D.ok then [fam1Inst G D.ℓ2 D.u2 (D.rr 0) (D.rr 1) (D.rr 2)] else []

/-- All found B-witnesses at active points. -/
def wits : List (List ℤ) :=
  (List.range D.H).flatMap fun j => if D.act j then (D.found j).map (fun w => encVec w.2) else []

def aux : List ℤ := pack D.wits

/-- Final output (all queries answered). -/
def final (sw : Bool) : List ℤ :=
  match D.pairs.find? (fun q => solB G q.1 q.2) with
  | some q => 1 :: catSol G sw q.1 q.2
  | none => 0 :: pack ((D.fam1 ++ D.fam2).map RInst.enc ++ [D.aux])

/-- The round function's output: the next query, or the final output. -/
def out (sw : Bool) : List ℤ := if D.ans.length < D.NQ then 2 :: D.query D.ans.length else D.final sw

end Dat

/-! ## The fixed schedule -/

section Sched
variable (G : Form1)

/-- Decode the outputs `o` (by call index) and the answers. -/
def datOf (ans : List (List ℤ)) (o : ℕ → List ℤ) : Dat G :=
  ⟨ℓv G (o 1) (o 2) (o 3), fun j => if j < 9 then o (4 + j) else [],
    fun j => if j < 9 then o (13 + j) else [], o 22, ans⟩

/-- Solver kind of call `i`: `0` FEAS, `1` ROW, `2` M06. -/
def kindOf (i : ℕ) : ℕ := if i = 0 then 0 else if i < 4 then 1 else if i < 22 then 0 else 2

/-- The input of call `i`, given the answers and the outputs `o t` of the earlier calls `t < i`. -/
noncomputable def build (ans : List (List ℤ)) (o : ℕ → List ℤ) (i : ℕ) : List ℤ :=
  if i = 0 then (sys0 G).enc
  else if i = 1 then (win1In G (o 0)).enc
  else if i = 2 then (win2In G (o 1)).enc
  else if i = 3 then (win3In G (o 1) (o 2)).enc
  else if i < 13 then
    (sideA G (hp (ℓv G (o 1) (o 2) (o 3)) (uOf G (ℓv G (o 1) (o 2) (o 3))) (i - 4))).enc
  else if i < 22 then
    (sideB G (hp (ℓv G (o 1) (o 2) (o 3)) (uOf G (ℓv G (o 1) (o 2) (o 3))) (i - 13))).enc
  else (datOf G ans o).m06In

/-- Run calls `0, …, i-1`. -/
noncomputable def runSched (S : Solvers) (ans : List (List ℤ)) : ℕ → List (List ℤ)
  | 0 => []
  | i + 1 => runSched S ans i ++
      [S.call (kindOf i) (build G ans (fun t => (runSched S ans i).getD t []) i)]

/-- The round function for `G` (`sw`: blocks swapped). -/
noncomputable def f22G (S : Solvers) (sw : Bool) (ans : List (List ℤ)) : List ℤ :=
  (datOf G ans fun t => (runSched G S ans 23).getD t []).out sw

/-- The solution transformer for `G`: `outP` is the final output of the round function,
`y` the solution of a family member. -/
def pt22G (sw : Bool) (outP y : List ℤ) : List ℤ :=
  match (unpack ((unpack (outP.drop 1)).getLastD [])).find?
      (fun w => solB G (fun i => y.getD i.val 0) (pv0 G.nB w)) with
  | some w => 1 :: catSol G sw (fun i => y.getD i.val 0) (pv0 G.nB w)
  | none => [0]

end Sched

/-- **The round function** `f (pack (F.enc :: answers))` of theorem_22. -/
noncomputable def f22 (S : Solvers) (F : Form1) (ans : List (List ℤ)) : List ℤ :=
  if F.nA < F.nB then f22G (swapForm F) S true ans else f22G F S false ans

/-- **The solution transformer** `Pt` of theorem_22 on `pack [F.enc, out, [j], encVec y]`. -/
def pt22 (F : Form1) (outP y : List ℤ) : List ℤ :=
  if F.nA < F.nB then pt22G (swapForm F) true outP y else pt22G F false outP y

end CongruencyTU.M09A
