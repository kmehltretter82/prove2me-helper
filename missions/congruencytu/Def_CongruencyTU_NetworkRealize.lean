import Mathlib

set_option linter.unusedSectionVars false

/-! # Realizing a network matrix by a tree: the procedure

The procedure behind Lemma 32 of Nägele, Santiago, Zenklusen, arXiv:2109.03148v3.
A tree vertex `x` is encoded as the set of rows `r` such that `x` lies on the head side of the
tree arc `r`. `realizeAux M S` computes such a family of row sets for the rows `S`, reading only
the matrix `M`; `realize M` numbers these sets and returns the tree arcs and the column arcs. -/

namespace CongruencyTU.NetworkRealize

open Finset
open scoped symmDiff

variable {U A : Type*} [DecidableEq U] [Fintype A]

/-- The entry that a column with ends `P` (tail) and `Q` (head) has in row `r`. -/
def ent (P Q : Finset U) (r : U) : ℤ := (if r ∈ Q then 1 else 0) - (if r ∈ P then 1 else 0)

/-- `(P, Q)` are ends of column `a` on the rows `S`. -/
def Rep (M : U → A → ℤ) (S : Finset U) (a : A) (P Q : Finset U) : Prop :=
  ∀ r ∈ S, M r a = ent P Q r

/-- `t` is the tail of the edge of row `r` in `V`. -/
def IsTail (V : Finset (Finset U)) (r : U) (t : Finset U) : Prop :=
  t ∈ V ∧ r ∉ t ∧ insert r t ∈ V

/-- The tail of the edge of row `r`. -/
noncomputable def tl (V : Finset (Finset U)) (r : U) : Finset U :=
  Classical.epsilon (IsTail V r)

def Link (M : U → A → ℤ) (S : Finset U) (u r s : U) : Prop :=
  r ∈ S.erase u ∧ s ∈ S.erase u ∧ ∃ a, M u a = 0 ∧ M r a ≠ 0 ∧ M s a ≠ 0

open Classical in
noncomputable def cls (M : U → A → ℤ) (S : Finset U) (u r : U) : Finset U :=
  (S.erase u).filter (fun s => Relation.ReflTransGen (Link M S u) r s)

noncomputable def classes (M : U → A → ℤ) (S : Finset U) (u : U) : Finset (Finset U) :=
  (S.erase u).image (cls M S u)

def Hits (M : U → A → ℤ) (u : U) (J : Finset U) (a : A) : Prop :=
  M u a ≠ 0 ∧ ∃ s ∈ J, M s a ≠ 0

def Hangs (M : U → A → ℤ) (u : U) (J I : Finset U) : Prop :=
  ∀ a b, Hits M u J a → Hits M u J b → ∀ r ∈ I, M u a * M r a = M u b * M r b

open Classical in
noncomputable def key (M : U → A → ℤ) (u : U) (J : Finset U) : ℕ :=
  2 * (Finset.univ.filter (Hits M u J)).card + (if Hangs M u J J then 1 else 0)

/-- A colouring of the classes such that classes of one colour are nested. -/
def GoodCol (M : U → A → ℤ) (S : Finset U) (u : U) (σ : Finset U → Prop) : Prop :=
  ∀ I ∈ classes M S u, ∀ J ∈ classes M S u, I ≠ J → (σ I ↔ σ J) →
    Hangs M u J I ∨ Hangs M u I J

/-- `q` is a common end, on the side `σ`, of all columns hitting `C`. -/
def QGood (M : U → A → ℤ) (u : U) (T C : Finset U) (V : Finset (Finset U)) (σ : Prop)
    (q : Finset U) : Prop :=
  q ∈ V ∧ (u ∈ q ↔ σ) ∧ ∀ a, Hits M u C a →
    ∃ p ∈ V, (Rep M T a q p ∨ Rep M T a p q) ∧ (u ∈ p ↔ ¬σ)

open Classical in
noncomputable def attach (M : U → A → ℤ) (u : U) (T C : Finset U) (σ : Prop)
    (V X : Finset (Finset U)) : Finset (Finset U) :=
  let X' := if (∀ r ∈ C, (u ∈ tl X r ↔ σ)) then X else X.image (fun v => insert u C \ v)
  let ρ := tl X' u
  let q := Classical.epsilon (QGood M u T C V σ)
  V.image (fun v => v ∪ ρ) ∪ (X'.image (fun v => v.erase u)).image (fun y => q ∪ y)

def StarCol (M : U → A → ℤ) (S c : Finset U) : Prop :=
  c ⊆ S ∧ ∀ a, ∀ r ∈ S, ∀ s ∈ S, r ≠ s → M r a ≠ 0 → M s a ≠ 0 →
    (M r a = M s a ↔ ¬(r ∈ c ↔ s ∈ c))

def star (S c : Finset U) : Finset (Finset U) := insert c (S.image (fun r => c ∆ {r}))

open Classical in
/-- The rows in `insert u C` when `C` runs over the classes, and everything attached so far. -/
noncomputable def glueAll (M : U → A → ℤ) (u : U) (σ : Finset U → Prop)
    (X : Finset U → Finset (Finset U)) : List (Finset U) → Finset U × Finset (Finset U)
  | [] => ({u}, {∅, {u}})
  | C :: L =>
    let p := glueAll M u σ X L
    (p.1 ∪ C, attach M u p.1 C (σ C) p.2 (X C))

/-- The classes, sorted by increasing key. They are attached from the end of the list. -/
noncomputable def order (M : U → A → ℤ) (S : Finset U) (u : U) : List (Finset U) :=
  (classes M S u).toList.insertionSort (fun I J => key M u I ≤ key M u J)

open Classical in
noncomputable def realizeAux (M : U → A → ℤ) (S : Finset U) : Finset (Finset U) :=
  if S = ∅ then {∅}
  else if h : ∃ u ∈ S, 2 ≤ (classes M S u).card then
    let u := h.choose
    let σ := Classical.epsilon (GoodCol M S u)
    (glueAll M u σ
      (fun C => if _hC : (insert u C).card < S.card then realizeAux M (insert u C) else ∅)
      (order M S u)).2
  else star S (Classical.epsilon (StarCol M S))
termination_by S.card

/-- Number the row sets and look up the tree arc of each row and the arc of each column. -/
noncomputable def label {k n : ℕ} (M : Fin k → Fin n → ℤ) (V : Finset (Finset (Fin k))) :
    (Fin k → Fin (k + 1) × Fin (k + 1)) × (Fin n → Fin (k + 1) × Fin (k + 1)) :=
  let num : Finset (Fin k) → Fin (k + 1) :=
    Function.invFun (fun i : Fin (k + 1) => V.toList.getD i.1 ∅)
  let ends : Fin n → Finset (Fin k) × Finset (Fin k) := fun a =>
    Classical.epsilon (fun e => e.1 ∈ V ∧ e.2 ∈ V ∧ Rep M Finset.univ a e.1 e.2)
  (fun r => (num (tl V r), num (insert r (tl V r))), fun a => (num (ends a).1, num (ends a).2))

/-- The realization of a matrix by tree arcs (first component) and column arcs (second). -/
noncomputable def realize {k n : ℕ} (M : Matrix (Fin k) (Fin n) ℤ) :
    (Fin k → Fin (k + 1) × Fin (k + 1)) × (Fin n → Fin (k + 1) × Fin (k + 1)) :=
  label M (realizeAux M Finset.univ)

end CongruencyTU.NetworkRealize
