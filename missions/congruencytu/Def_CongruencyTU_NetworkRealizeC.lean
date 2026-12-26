import Mathlib

set_option linter.unusedSectionVars false

/-! # Realizing a network matrix by a tree: an executable procedure

Computable counterpart of `CongruencyTU.NetworkRealize.realize` (same recursion, same invariants,
Lemma 32 of Nägele, Santiago, Zenklusen, arXiv:2109.03148v3), without `Classical.epsilon`,
`Classical.choose`, `Finset.toList` or `Function.invFun`. Every choice is made canonical:
* sets of rows are listed by `Finset.sort` (by the sorted list of their elements);
* reachability is a closure computed with `|domain| + 1` rounds (`reach`);
* the colourings (sides of the classes, colours of the star case) are parity classes of a
  closure from the first element of each component (`twoCol`);
* the first row `u` with two classes, the common end `q`, the tail of a row, the ends of a column
  are found with `List.find?` in the sorted lists.
Every definition here compiles without `noncomputable`. -/

namespace CongruencyTU.NetworkRealizeC

open Finset
open scoped symmDiff

/-! ### Generic closure and parity colouring -/

section Generic

variable {α : Type*} [DecidableEq α]

/-- One round of the closure: add all successors inside `dom`. -/
def grow (dom : Finset α) (adj : α → α → Prop) [DecidableRel adj] (s : Finset α) : Finset α :=
  s ∪ dom.filter (fun y => ∃ x ∈ s, adj x y)

/-- The elements reachable from `x` (inside `dom`), after `|dom| + 1` rounds. -/
def reach (dom : Finset α) (adj : α → α → Prop) [DecidableRel adj] (x : α) : Finset α :=
  (grow dom adj)^[dom.card + 1] {x}

/-- The edges of the parity graph on `α × Bool`: `E1` flips the colour, `E2` keeps it. -/
def colAdj (E1 E2 : α → α → Prop) (p q : α × Bool) : Prop :=
  (E1 p.1 q.1 ∧ q.2 = !p.2) ∨ (E2 p.1 q.1 ∧ q.2 = p.2)

instance (E1 E2 : α → α → Prop) [DecidableRel E1] [DecidableRel E2] :
    DecidableRel (colAdj E1 E2) := fun p q => by unfold colAdj; infer_instance

/-- The union of the two relations. -/
def anyAdj (E1 E2 : α → α → Prop) (x y : α) : Prop := E1 x y ∨ E2 x y

instance (E1 E2 : α → α → Prop) [DecidableRel E1] [DecidableRel E2] :
    DecidableRel (anyAdj E1 E2) := fun p q => by unfold anyAdj; infer_instance

/-- The first element of the list in the component of `x`. -/
def root (l : List α) (E1 E2 : α → α → Prop) [DecidableRel E1] [DecidableRel E2] (x : α) : α :=
  (l.find? (fun y => decide (y ∈ reach l.toFinset (anyAdj E1 E2) x))).getD x

/-- A colouring of the elements of `l`: `E1 x y` forces different colours, `E2 x y` equal colours
(when such a colouring exists). The colour of `x` is the parity of the paths from the root. -/
def twoCol (l : List α) (E1 E2 : α → α → Prop) [DecidableRel E1] [DecidableRel E2] (x : α) : Bool :=
  decide ((x, true) ∈ reach (l.toFinset ×ˢ (Finset.univ : Finset Bool)) (colAdj E1 E2)
    (root l E1 E2 x, false))

end Generic

/-! ### Rows, columns, vertices as sets -/

variable {U A : Type*} [LinearOrder U] [Fintype A]

/-- The sorted list of the elements of a finite set of rows. -/
def fkey (s : Finset U) : List U := s.sort (· ≤ ·)

instance : IsTrans (Finset U) (fun a b => fkey a ≤ fkey b) := ⟨fun _ _ _ => le_trans⟩

instance : Std.Total (fun a b : Finset U => fkey a ≤ fkey b) := ⟨fun _ _ => le_total _ _⟩

instance : Std.Antisymm (fun a b : Finset U => fkey a ≤ fkey b) :=
  ⟨fun a b h1 h2 => by
    have h : fkey a = fkey b := le_antisymm h1 h2
    have : a = b := by
      have ha := Finset.sort_toFinset (r := ((· ≤ ·) : U → U → Prop)) a
      have hb := Finset.sort_toFinset (r := ((· ≤ ·) : U → U → Prop)) b
      unfold fkey at h
      rw [← ha, ← hb, h]
    exact this⟩

/-- The vertices, as a list sorted by `fkey`. -/
def fl (V : Finset (Finset U)) : List (Finset U) := V.sort (fun a b => fkey a ≤ fkey b)

/-- The entry that a column with ends `P` (tail) and `Q` (head) has in row `r`. -/
def ent (P Q : Finset U) (r : U) : ℤ := (if r ∈ Q then 1 else 0) - (if r ∈ P then 1 else 0)

/-- `(P, Q)` are ends of column `a` on the rows `S`. -/
def Rep (M : U → A → ℤ) (S : Finset U) (a : A) (P Q : Finset U) : Prop :=
  ∀ r ∈ S, M r a = ent P Q r

instance (M : U → A → ℤ) (S : Finset U) (a : A) (P Q : Finset U) : Decidable (Rep M S a P Q) := by
  unfold Rep; infer_instance

/-- `t` is the tail of the edge of row `r` in `V`. -/
def IsTail (V : Finset (Finset U)) (r : U) (t : Finset U) : Prop :=
  t ∈ V ∧ r ∉ t ∧ insert r t ∈ V

instance (V : Finset (Finset U)) (r : U) (t : Finset U) : Decidable (IsTail V r t) := by
  unfold IsTail; infer_instance

/-- The tail of the edge of row `r`: the first one in the sorted list. -/
def tl (V : Finset (Finset U)) (r : U) : Finset U :=
  ((fl V).find? (fun t => decide (IsTail V r t))).getD ∅

def Link (M : U → A → ℤ) (S : Finset U) (u r s : U) : Prop :=
  r ∈ S.erase u ∧ s ∈ S.erase u ∧ ∃ a, M u a = 0 ∧ M r a ≠ 0 ∧ M s a ≠ 0

instance (M : U → A → ℤ) (S : Finset U) (u : U) : DecidableRel (Link M S u) :=
  fun r s => by unfold Link; infer_instance

def cls (M : U → A → ℤ) (S : Finset U) (u r : U) : Finset U :=
  (S.erase u).filter (fun s => s ∈ reach (S.erase u) (Link M S u) r)

/-- The classes, as a list without repetitions (listed by their smallest element). -/
def classesL (M : U → A → ℤ) (S : Finset U) (u : U) : List (Finset U) :=
  (((S.erase u).sort (· ≤ ·)).map (cls M S u)).dedup

def classes (M : U → A → ℤ) (S : Finset U) (u : U) : Finset (Finset U) :=
  (S.erase u).image (cls M S u)

def Hits (M : U → A → ℤ) (u : U) (J : Finset U) (a : A) : Prop :=
  M u a ≠ 0 ∧ ∃ s ∈ J, M s a ≠ 0

instance (M : U → A → ℤ) (u : U) (J : Finset U) (a : A) : Decidable (Hits M u J a) := by
  unfold Hits; infer_instance

def Hangs (M : U → A → ℤ) (u : U) (J I : Finset U) : Prop :=
  ∀ a b, Hits M u J a → Hits M u J b → ∀ r ∈ I, M u a * M r a = M u b * M r b

instance (M : U → A → ℤ) (u : U) (J I : Finset U) : Decidable (Hangs M u J I) := by
  unfold Hangs; infer_instance

def key (M : U → A → ℤ) (u : U) (J : Finset U) : ℕ :=
  2 * (Finset.univ.filter (Hits M u J)).card + (if Hangs M u J J then 1 else 0)

/-- A colouring of the classes such that classes of one colour are nested. -/
def GoodCol (M : U → A → ℤ) (S : Finset U) (u : U) (σ : Finset U → Prop) : Prop :=
  ∀ I ∈ classes M S u, ∀ J ∈ classes M S u, I ≠ J → (σ I ↔ σ J) →
    Hangs M u J I ∨ Hangs M u I J

/-- The canonical colouring of the classes. -/
def sigC (M : U → A → ℤ) (S : Finset U) (u : U) : Finset U → Bool :=
  twoCol (classesL M S u)
    (fun I J => I ≠ J ∧ ¬ (Hangs M u J I ∨ Hangs M u I J)) (fun _ _ => False)

/-- `q` is a common end, on the side `σ`, of all columns hitting `C`. -/
def QGood (M : U → A → ℤ) (u : U) (T C : Finset U) (V : Finset (Finset U)) (σ : Prop)
    (q : Finset U) : Prop :=
  q ∈ V ∧ (u ∈ q ↔ σ) ∧ ∀ a, Hits M u C a →
    ∃ p ∈ V, (Rep M T a q p ∨ Rep M T a p q) ∧ (u ∈ p ↔ ¬σ)

instance (M : U → A → ℤ) (u : U) (T C : Finset U) (V : Finset (Finset U)) (σ : Prop) [Decidable σ]
    (q : Finset U) : Decidable (QGood M u T C V σ q) := by
  unfold QGood; infer_instance

/-- The canonical common end: the first good vertex in the sorted list. -/
def qC (M : U → A → ℤ) (u : U) (T C : Finset U) (σ : Bool) (V : Finset (Finset U)) :
    Finset U :=
  ((fl V).find? (fun q => decide (QGood M u T C V (σ = true) q))).getD ∅

def attach (M : U → A → ℤ) (u : U) (T C : Finset U) (σ : Bool)
    (V X : Finset (Finset U)) : Finset (Finset U) :=
  let X' := if (∀ r ∈ C, (u ∈ tl X r ↔ σ = true)) then X else X.image (fun v => insert u C \ v)
  let ρ := tl X' u
  let q := qC M u T C σ V
  V.image (fun v => v ∪ ρ) ∪ (X'.image (fun v => v.erase u)).image (fun y => q ∪ y)

def StarCol (M : U → A → ℤ) (S c : Finset U) : Prop :=
  c ⊆ S ∧ ∀ a, ∀ r ∈ S, ∀ s ∈ S, r ≠ s → M r a ≠ 0 → M s a ≠ 0 →
    (M r a = M s a ↔ ¬(r ∈ c ↔ s ∈ c))

def star (S c : Finset U) : Finset (Finset U) := insert c (S.image (fun r => c ∆ {r}))

/-- The canonical colour class of the star case. -/
def starC (M : U → A → ℤ) (S : Finset U) : Finset U :=
  S.filter (fun r => twoCol (S.sort (· ≤ ·))
    (fun r s => r ≠ s ∧ ∃ a, M r a ≠ 0 ∧ M s a ≠ 0 ∧ M r a = M s a)
    (fun r s => r ≠ s ∧ ∃ a, M r a ≠ 0 ∧ M s a ≠ 0 ∧ M r a ≠ M s a) r = true)

/-- The rows in `insert u C` when `C` runs over the classes, and everything attached so far. -/
def glueAll (M : U → A → ℤ) (u : U) (σ : Finset U → Bool)
    (X : Finset U → Finset (Finset U)) : List (Finset U) → Finset U × Finset (Finset U)
  | [] => ({u}, {∅, {u}})
  | C :: L =>
    let p := glueAll M u σ X L
    (p.1 ∪ C, attach M u p.1 C (σ C) p.2 (X C))

/-- The classes, sorted by increasing key. They are attached from the end of the list. -/
def order (M : U → A → ℤ) (S : Finset U) (u : U) : List (Finset U) :=
  (classesL M S u).insertionSort (fun I J => key M u I ≤ key M u J)

/-- The first row with at least two classes, if there is one. -/
def firstU (M : U → A → ℤ) (S : Finset U) : Option U :=
  (S.sort (· ≤ ·)).find? (fun u => decide (2 ≤ (classes M S u).card))

def realizeAux (M : U → A → ℤ) (S : Finset U) : Finset (Finset U) :=
  if S = ∅ then {∅}
  else match firstU M S with
  | some u =>
    glueAll M u (sigC M S u)
      (fun C => if _hC : (insert u C).card < S.card then realizeAux M (insert u C) else ∅)
      (order M S u) |>.2
  | none => star S (starC M S)
termination_by S.card

/-- Number the row sets and look up the tree arc of each row and the arc of each column. -/
def label {k n : ℕ} (M : Fin k → Fin n → ℤ) (V : Finset (Finset (Fin k))) :
    (Fin k → Fin (k + 1) × Fin (k + 1)) × (Fin n → Fin (k + 1) × Fin (k + 1)) :=
  let num : Finset (Fin k) → Fin (k + 1) := fun x =>
    ⟨min ((fl V).idxOf x) k, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  let ends : Fin n → Finset (Fin k) × Finset (Fin k) := fun a =>
    (((fl V).flatMap fun P => (fl V).map fun Q => (P, Q)).find?
      (fun e => decide (Rep M Finset.univ a e.1 e.2))).getD (∅, ∅)
  (fun r => (num (tl V r), num (insert r (tl V r))), fun a => (num (ends a).1, num (ends a).2))

/-- The realization of a matrix by tree arcs (first component) and column arcs (second). -/
def realizeC {k n : ℕ} (M : Matrix (Fin k) (Fin n) ℤ) :
    (Fin k → Fin (k + 1) × Fin (k + 1)) × (Fin n → Fin (k + 1) × Fin (k + 1)) :=
  label M (realizeAux M Finset.univ)

end CongruencyTU.NetworkRealizeC
