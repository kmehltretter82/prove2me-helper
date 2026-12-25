import Mathlib
import Definitions.Def_CongruencyTU_Sums
import Definitions.Def_CongruencyTU_Core

open Matrix

namespace CongruencyTU
namespace XD

/-! Extension of a decomposition along a chain of deletions (Artmann, Lemma B.4).

All three kinds of sums are treated at once: a summand is a block matrix `(A e; h K)` where the
corner `K` has no rows or columns when the kind does not use them. The invariant `G` describes a
decomposition of the submatrix of `T` on rows `IA ∪ IB` and columns `JA ∪ JB`. It is symmetric under
exchanging the two blocks and under transposition, so only one restored line has to be treated. -/

lemma tu_of {m n m' n' : Type*} {A : Matrix m n ℤ} {B : Matrix m' n' ℤ}
    (hA : A.IsTotallyUnimodular) (f : m' → m) (g : n' → n) (h : ∀ i j, B i j = A (f i) (g j)) :
    B.IsTotallyUnimodular := by
  have : B = A.submatrix f g := by ext i j; exact h i j
  rw [this]; exact hA.submatrix f g

/-- Rows that are signed copies (or zero multiples) of rows of a TU matrix form a TU matrix. -/
lemma tu_scale {m n m' : Type*} {A : Matrix m n ℤ} {B : Matrix m' n ℤ}
    (hA : A.IsTotallyUnimodular) (f : m' → m) (s : m' → SignType)
    (h : ∀ i j, B i j = (s i : ℤ) * A (f i) j) : B.IsTotallyUnimodular := by
  intro k p q _ _
  have h1 : B.submatrix p q
      = of fun i j => ((s (p i) : SignType) : ℤ) * (A.submatrix (f ∘ p) q) i j := by
    ext i j; simp [h]
  rw [h1, det_mul_column]
  obtain ⟨t, ht⟩ := (isTotallyUnimodular_iff A).1 hA k (f ∘ p) q
  refine ⟨(∏ i, s (p i)) * t, ?_⟩
  rw [SignType.coe_mul, ht]
  congr 1
  exact map_prod (SignType.castHom (α := ℤ)) _ _

/-- Block matrices, written with plain functions. -/
def bl {m n r q : Type*} (A : m → n → ℤ) (E : m → q → ℤ) (H : r → n → ℤ) (K : r → q → ℤ) :
    Matrix (m ⊕ r) (n ⊕ q) ℤ
  | .inl i, .inl j => A i j
  | .inl i, .inr j => E i j
  | .inr i, .inl j => H i j
  | .inr i, .inr j => K i j

/-- The summand `(A e; h K)` cut out of `T`. -/
def L {R C ρ γ : Type} (T : Matrix R C ℤ) (e : R → ℤ) (h : C → ℤ) (K : Matrix ρ γ ℤ)
    (I : Finset R) (J : Finset C) : Matrix ({i // i ∈ I} ⊕ ρ) ({j // j ∈ J} ⊕ γ) ℤ :=
  bl (fun i j => T i.1 j.1) (fun i _ => e i.1) (fun _ j => h j.1) K

section
variable {R C ρ γ : Type} (T : Matrix R C ℤ) (e : R → ℤ) (h : C → ℤ) (K : Matrix ρ γ ℤ)
    (I : Finset R) (J : Finset C)
@[simp] lemma L_ll (i : {i // i ∈ I}) (j : {j // j ∈ J}) :
    L T e h K I J (.inl i) (.inl j) = T i.1 j.1 := rfl
@[simp] lemma L_lr (i : {i // i ∈ I}) (j : γ) : L T e h K I J (.inl i) (.inr j) = e i.1 := rfl
@[simp] lemma L_rl (i : ρ) (j : {j // j ∈ J}) : L T e h K I J (.inr i) (.inl j) = h j.1 := rfl
@[simp] lemma L_rr (i : ρ) (j : γ) : L T e h K I J (.inr i) (.inr j) = K i j := rfl
end

lemma L_transpose {R C ρ γ : Type} (T : Matrix R C ℤ) (e : R → ℤ) (h : C → ℤ) (K : Matrix ρ γ ℤ)
    (I : Finset R) (J : Finset C) : L Tᵀ h e Kᵀ J I = (L T e h K I J)ᵀ := by
  ext (i | i) (j | j) <;> rfl

structure G {R C ρ γ ρ' γ' : Type} [DecidableEq R] [DecidableEq C] (T : Matrix R C ℤ)
    (K : Matrix ρ γ ℤ) (K' : Matrix ρ' γ' ℤ) (u v : ℤ) (IA IB : Finset R) (JA JB : Finset C)
    (e : R → ℤ) (f : C → ℤ) (g : R → ℤ) (h : C → ℤ) : Prop where
  dI : Disjoint IA IB
  dJ : Disjoint JA JB
  left : (L T e h K IA JA).IsTotallyUnimodular
  right : (L T g f K' IB JB).IsTotallyUnimodular
  ab : ∀ i ∈ IA, ∀ j ∈ JB, T i j = u * (e i * f j)
  ba : ∀ i ∈ IB, ∀ j ∈ JA, T i j = v * (g i * h j)

/-- The submatrix `T[I, J]` has a decomposition with prescribed corners and size bounds. -/
def Good {R C ρ γ ρ' γ' : Type} [DecidableEq R] [DecidableEq C] (T : Matrix R C ℤ)
    (K : Matrix ρ γ ℤ) (K' : Matrix ρ' γ' ℤ) (u v : ℤ) (a b c d : ℕ)
    (I : Finset R) (J : Finset C) : Prop :=
  ∃ IA IB JA JB e f g h, G T K K' u v IA IB JA JB e f g h ∧ I = IA ∪ IB ∧ J = JA ∪ JB ∧
    a ≤ IA.card ∧ b ≤ IB.card ∧ c ≤ JA.card ∧ d ≤ JB.card

section
variable {R C ρ γ ρ' γ' : Type} [DecidableEq R] [DecidableEq C] {T : Matrix R C ℤ}
  {K : Matrix ρ γ ℤ} {K' : Matrix ρ' γ' ℤ} {u v : ℤ} {a b c d : ℕ}

lemma G.swap {IA IB : Finset R} {JA JB : Finset C} {e f g h}
    (H : G T K K' u v IA IB JA JB e f g h) : G T K' K v u IB IA JB JA g h e f :=
  ⟨H.dI.symm, H.dJ.symm, H.right, H.left, H.ba, H.ab⟩

lemma G.transpose {IA IB : Finset R} {JA JB : Finset C} {e f g h}
    (H : G T K K' u v IA IB JA JB e f g h) : G Tᵀ Kᵀ K'ᵀ v u JA JB IA IB h g f e := by
  refine ⟨H.dJ, H.dI, ?_, ?_, ?_, ?_⟩
  · rw [L_transpose]; exact H.left.transpose
  · rw [L_transpose]; exact H.right.transpose
  · intro j hj i hi
    rw [transpose_apply, H.ba i hi j hj, mul_comm (g i)]
  · intro j hj i hi
    rw [transpose_apply, H.ab i hi j hj, mul_comm (e i)]

lemma Good.swap {I : Finset R} {J : Finset C} (H : Good T K K' u v a b c d I J) :
    Good T K' K v u b a d c I J := by
  obtain ⟨IA, IB, JA, JB, e, f, g, h, H, hI, hJ, h1, h2, h3, h4⟩ := H
  exact ⟨IB, IA, JB, JA, g, h, e, f, H.swap, by rw [hI, Finset.union_comm],
    by rw [hJ, Finset.union_comm], h2, h1, h4, h3⟩

lemma Good.transpose {I : Finset R} {J : Finset C} (H : Good T K K' u v a b c d I J) :
    Good Tᵀ Kᵀ K'ᵀ v u c d a b J I := by
  obtain ⟨IA, IB, JA, JB, e, f, g, h, H, hI, hJ, h1, h2, h3, h4⟩ := H
  exact ⟨JA, JB, IA, IB, h, g, f, e, H.transpose, hJ, hI, h3, h4, h1, h2⟩

/-- Restoring a row to block `A`. -/
lemma G.addRow {IA IB : Finset R} {JA JB : Finset C} {e f g h}
    (H : G T K K' u v IA IB JA JB e f g h) {i : R} (hiA : i ∉ IA) (hiB : i ∉ IB) (e0 : ℤ)
    (hB : ∀ j ∈ JB, T i j = u * (e0 * f j))
    (hA : (e0 = 0 ∧ ((∀ j ∈ JA, T i j = 0) ∨ ∃ j0 ∈ JA, ∃ s : SignType, T i j0 = s ∧
            ∀ j ∈ JA, j ≠ j0 → T i j = 0)) ∨
          ∃ l ∈ IA, ∃ s : SignType, e0 = s * e l ∧ ∀ j ∈ JA, T i j = s * T l j) :
    G T K K' u v (insert i IA) IB JA JB (Function.update e i e0) f g h := by
  have hne : ∀ x ∈ IA, x ≠ i := fun x hx hxi => hiA (hxi ▸ hx)
  refine ⟨?_, H.dJ, ?_, H.right, ?_, H.ba⟩
  · exact Finset.disjoint_insert_left.2 ⟨hiB, H.dI⟩
  · rcases hA with ⟨he0, hA⟩ | ⟨l, hl, s, he0, hA⟩
    · have key : ∀ w : Matrix Unit ({j // j ∈ JA} ⊕ γ) ℤ,
          (∀ j, w () (.inl j) = T i j.1) → (∀ y, w () (.inr y) = 0) →
          (fromRows (L T e h K IA JA) w).IsTotallyUnimodular →
          (L T (Function.update e i e0) h K (insert i IA) JA).IsTotallyUnimodular := by
        intro w hw1 hw2 hw
        refine tu_of hw (Sum.elim (fun x => if hx : x.1 ∈ IA then .inl (.inl ⟨x.1, hx⟩)
          else .inr ()) (fun r => .inl (.inr r))) id ?_
        rintro (⟨x, hx⟩ | r) (j | y)
        · by_cases hxA : x ∈ IA
          · simp [hxA]
          · obtain rfl : x = i := by simpa [hxA] using hx
            simp [hxA, hw1]
        · by_cases hxA : x ∈ IA
          · simp [hxA, hne x hxA]
          · obtain rfl : x = i := by simpa [hxA] using hx
            simp [hxA, hw2, he0]
        · simp
        · simp
      classical
      rcases hA with hA | ⟨j0, hj0, s, hs, hA⟩
      · refine key (fun _ _ => 0) (fun j => (hA j.1 j.2).symm) (fun _ => rfl) ?_
        refine H.left.fromRows_unitlike fun ⟨z⟩ _ => ⟨z, 0, ?_⟩
        ext x; simp
      · refine key (fun _ => Pi.single (.inl ⟨j0, hj0⟩) (s : ℤ)) ?_ ?_ ?_
        · intro j
          by_cases hj : j.1 = j0
          · obtain ⟨j, hj'⟩ := j
            obtain rfl : j = j0 := hj
            simp [hs]
          · rw [hA j.1 j.2 hj, Pi.single_eq_of_ne]
            intro h'
            exact hj (congrArg Subtype.val (Sum.inl.inj h'))
        · intro y; simp
        · exact H.left.fromRows_unitlike fun _ _ => ⟨_, s, rfl⟩
    · refine tu_scale H.left (Sum.elim (fun x => if hx : x.1 ∈ IA then .inl ⟨x.1, hx⟩
          else .inl ⟨l, hl⟩) .inr) (Sum.elim (fun x => if x.1 ∈ IA then 1 else s) (fun _ => 1)) ?_
      rintro (⟨x, hx⟩ | r) (j | y)
      · by_cases hxA : x ∈ IA
        · simp [hxA]
        · obtain rfl : x = i := by simpa [hxA] using hx
          simp [hxA, hA j.1 j.2]
      · by_cases hxA : x ∈ IA
        · simp [hxA, hne x hxA]
        · obtain rfl : x = i := by simpa [hxA] using hx
          simp [hxA, he0]
      · simp
      · simp
  · intro x hx j hj
    rcases Finset.mem_insert.1 hx with rfl | hx
    · simpa using hB j hj
    · rw [Function.update_of_ne (hne x hx)]; exact H.ab x hx j hj

lemma G.good_addRow {IA IB : Finset R} {JA JB : Finset C} {e f g h}
    (H : G T K K' u v IA IB JA JB e f g h) {i : R} (hi : i ∉ IA ∪ IB) (e0 : ℤ)
    (h1 : a ≤ IA.card) (h2 : b ≤ IB.card) (h3 : c ≤ JA.card) (h4 : d ≤ JB.card)
    (hB : ∀ j ∈ JB, T i j = u * (e0 * f j))
    (hA : (e0 = 0 ∧ ((∀ j ∈ JA, T i j = 0) ∨ ∃ j0 ∈ JA, ∃ s : SignType, T i j0 = s ∧
            ∀ j ∈ JA, j ≠ j0 → T i j = 0)) ∨
          ∃ l ∈ IA, ∃ s : SignType, e0 = s * e l ∧ ∀ j ∈ JA, T i j = s * T l j) :
    Good T K K' u v a b c d (insert i (IA ∪ IB)) (JA ∪ JB) := by
  rw [Finset.mem_union, not_or] at hi
  exact ⟨_, _, _, _, _, _, _, _, H.addRow hi.1 hi.2 e0 hB hA, by rw [Finset.insert_union], rfl,
    h1.trans (Finset.card_le_card (Finset.subset_insert _ _)), h2, h3, h4⟩

lemma Good.row {I : Finset R} {J : Finset C} (H : Good T K K' u v a b c d I J) {i : R}
    (hi : i ∉ I) (hT : ∀ j, T i j ∈ Set.range (SignType.cast : SignType → ℤ))
    (hr : (J.filter fun j => T i j ≠ 0).card ≤ 1 ∨
      ∃ l ∈ I, (∀ j ∈ J, T l j = T i j) ∨ (∀ j ∈ J, T l j = -T i j)) :
    Good T K K' u v a b c d (insert i I) J := by
  obtain ⟨IA, IB, JA, JB, e, f, g, h, H, rfl, rfl, h1, h2, h3, h4⟩ := H
  rcases hr with hr | ⟨l, hl, hr⟩
  · have hu : ∀ x ∈ JA ∪ JB, T i x ≠ 0 → ∀ j ∈ JA ∪ JB, j ≠ x → T i j = 0 := by
      intro x hx hx0 j hj hjx
      by_contra hj0
      exact hjx (Finset.card_le_one.1 hr j (Finset.mem_filter.2 ⟨hj, hj0⟩) x
        (Finset.mem_filter.2 ⟨hx, hx0⟩))
    by_cases hB : ∀ j ∈ JB, T i j = 0
    · refine H.good_addRow hi 0 h1 h2 h3 h4 (fun j hj => by simp [hB j hj]) (.inl ⟨rfl, ?_⟩)
      by_cases hA : ∀ j ∈ JA, T i j = 0
      · exact .inl hA
      · push Not at hA
        obtain ⟨x, hx, hx0⟩ := hA
        obtain ⟨s, hs⟩ := hT x
        exact .inr ⟨x, hx, s, hs.symm, fun j hj hjx =>
          hu x (Finset.mem_union_left _ hx) hx0 j (Finset.mem_union_left _ hj) hjx⟩
    · push Not at hB
      obtain ⟨x, hx, hx0⟩ := hB
      obtain ⟨s, hs⟩ := hT x
      have hx' := Finset.mem_union_right JA hx
      rw [Finset.union_comm IA, Finset.union_comm JA]
      rw [Finset.union_comm IA] at hi
      refine (H.swap.good_addRow hi 0 h2 h1 h4 h3 (fun j hj => ?_) (.inl ⟨rfl, .inr
        ⟨x, hx, s, hs.symm, fun j hj hjx => hu x hx' hx0 j (Finset.mem_union_right _ hj) hjx⟩⟩)).swap
      have hjx : j ≠ x := fun hjx => Finset.disjoint_left.1 H.dJ hj (hjx ▸ hx)
      simp [hu x hx' hx0 j (Finset.mem_union_left _ hj) hjx]
  · obtain ⟨s, hs⟩ : ∃ s : SignType, ∀ j ∈ JA ∪ JB, T i j = s * T l j := by
      rcases hr with hr | hr
      · exact ⟨1, fun j hj => by simp [hr j hj]⟩
      · exact ⟨-1, fun j hj => by simp [hr j hj]⟩
    rcases Finset.mem_union.1 hl with hl | hl
    · refine H.good_addRow hi (s * e l) h1 h2 h3 h4 (fun j hj => ?_) (.inr ⟨l, hl, s, rfl,
        fun j hj => hs j (Finset.mem_union_left _ hj)⟩)
      rw [hs j (Finset.mem_union_right _ hj), H.ab l hl j hj]; ring
    · rw [Finset.union_comm IA, Finset.union_comm JA]
      rw [Finset.union_comm IA] at hi
      refine (H.swap.good_addRow hi (s * g l) h2 h1 h4 h3 (fun j hj => ?_) (.inr ⟨l, hl, s, rfl,
        fun j hj => hs j (Finset.mem_union_right _ hj)⟩)).swap
      rw [hs j (Finset.mem_union_left _ hj), H.ba l hl j hj]; ring

end

lemma good_of_step {k n : ℕ} {ρ γ ρ' γ' : Type} {T : Matrix (Fin k) (Fin n) ℤ}
    (hT : T.IsTotallyUnimodular) {K : Matrix ρ γ ℤ} {K' : Matrix ρ' γ' ℤ} {u v : ℤ} {a b c d : ℕ}
    {x y : Finset (Fin k) × Finset (Fin n)} (hs : DelStep T x y)
    (H : Good T K K' u v a b c d y.1 y.2) : Good T K K' u v a b c d x.1 x.2 := by
  cases hs with
  | rowSparse I J i hi h =>
    have := H.row (Finset.notMem_erase i I) (hT.apply i) (.inl h)
    rwa [Finset.insert_erase hi] at this
  | rowRepeat I J i i' hi hi' hne h =>
    have := H.row (Finset.notMem_erase i I) (hT.apply i)
      (.inr ⟨i', Finset.mem_erase.2 ⟨hne, hi'⟩, h⟩)
    rwa [Finset.insert_erase hi] at this
  | colSparse I J j hj h =>
    have := (H.transpose.row (Finset.notMem_erase j J) (fun i => hT.apply i j) (.inl h)).transpose
    rwa [Finset.insert_erase hj] at this
  | colRepeat I J j j' hj hj' hne h =>
    have := (H.transpose.row (Finset.notMem_erase j J) (fun i => hT.apply i j)
      (.inr ⟨j', Finset.mem_erase.2 ⟨hne, hj'⟩, h⟩)).transpose
    rwa [Finset.insert_erase hj] at this

lemma good_of_reachable {k n : ℕ} {ρ γ ρ' γ' : Type} {T : Matrix (Fin k) (Fin n) ℤ}
    (hT : T.IsTotallyUnimodular) {K : Matrix ρ γ ℤ} {K' : Matrix ρ' γ' ℤ} {u v : ℤ} {a b c d : ℕ}
    {x y : Finset (Fin k) × Finset (Fin n)} (hs : Relation.ReflTransGen (DelStep T) x y)
    (H : Good T K K' u v a b c d y.1 y.2) : Good T K K' u v a b c d x.1 x.2 := by
  induction hs using Relation.ReflTransGen.head_induction_on with
  | refl => exact H
  | head h' _ ih => exact good_of_step hT h' ih

/-- `IsSumOf`, uniformly in the kind. -/
def DG {k n : ℕ} {ρ γ ρ' γ' : Type} (d : Decomp k n) (K : Matrix ρ γ ℤ) (K' : Matrix ρ' γ' ℤ)
    (u v : ℤ) (T : Matrix (Fin k) (Fin n) ℤ) : Prop :=
  Function.Bijective d.rows ∧ Function.Bijective d.cols ∧ 2 ≤ d.nA ∧ 2 ≤ d.nB ∧
  (bl d.A (fun i _ => d.e i) (fun _ j => d.h j) K).IsTotallyUnimodular ∧
  (bl d.B (fun i _ => d.g i) (fun _ j => d.f j) K').IsTotallyUnimodular ∧
  ∀ i j, T i j = bl d.A (fun a b => u * (d.e a * d.f b)) (fun b a => v * (d.g b * d.h a))
    d.B (d.rows i) (d.cols j)

lemma good_of_DG {k n k' n' : ℕ} {ρ γ ρ' γ' : Type} {T : Matrix (Fin k) (Fin n) ℤ}
    {K : Matrix ρ γ ℤ} {K' : Matrix ρ' γ' ℤ} {u v : ℤ} {I : Finset (Fin k)} {J : Finset (Fin n)}
    (eI : Fin k' ≃ {i // i ∈ I}) (eJ : Fin n' ≃ {j // j ∈ J}) (d : Decomp k' n')
    (H : DG d K K' u v (T.submatrix (fun a => (eI a).1) (fun b => (eJ b).1))) :
    Good T K K' u v 0 0 2 2 I J := by
  obtain ⟨hr, hc, h2A, h2B, hL, hR, hT⟩ := H
  let φ := (Equiv.ofBijective _ hr).symm.trans eI
  let ψ := (Equiv.ofBijective _ hc).symm.trans eJ
  have hφ : ∀ x, d.rows (eI.symm (φ x)) = x := fun x => by
    change d.rows (eI.symm (eI ((Equiv.ofBijective _ hr).symm x))) = x
    rw [eI.symm_apply_apply]
    exact (Equiv.ofBijective _ hr).apply_symm_apply x
  have hψ : ∀ x, d.cols (eJ.symm (ψ x)) = x := fun x => by
    change d.cols (eJ.symm (eJ ((Equiv.ofBijective _ hc).symm x))) = x
    rw [eJ.symm_apply_apply]
    exact (Equiv.ofBijective _ hc).apply_symm_apply x
  have hT' : ∀ x y, T (φ x).1 (ψ y).1 = bl d.A (fun a b => u * (d.e a * d.f b))
      (fun b a => v * (d.g b * d.h a)) d.B x y := by
    intro x y
    have := hT (eI.symm (φ x)) (eJ.symm (ψ y))
    rw [hφ, hψ] at this
    simpa using this
  have iφ : Function.Injective fun x => (φ x).1 := Subtype.val_injective.comp φ.injective
  have iψ : Function.Injective fun x => (ψ x).1 := Subtype.val_injective.comp ψ.injective
  let αA : Fin d.kA → Fin k := fun a => (φ (.inl a)).1
  let αB : Fin d.kB → Fin k := fun a => (φ (.inr a)).1
  let βA : Fin d.nA → Fin n := fun a => (ψ (.inl a)).1
  let βB : Fin d.nB → Fin n := fun a => (ψ (.inr a)).1
  have iαA : Function.Injective αA := iφ.comp Sum.inl_injective
  have iαB : Function.Injective αB := iφ.comp Sum.inr_injective
  have iβA : Function.Injective βA := iψ.comp Sum.inl_injective
  have iβB : Function.Injective βB := iψ.comp Sum.inr_injective
  have inv : ∀ {p q : ℕ} (α : Fin p → Fin q), ∃ r : {i // i ∈ Finset.univ.image α} → Fin p,
      ∀ x, x.1 = α (r x) := by
    intro p q α
    have : ∀ x : {i // i ∈ Finset.univ.image α}, ∃ y, x.1 = α y := by
      rintro ⟨x, hx⟩
      obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hx
      exact ⟨y, hy.symm⟩
    exact ⟨fun x => (this x).choose, fun x => (this x).choose_spec⟩
  refine ⟨Finset.univ.image αA, Finset.univ.image αB, Finset.univ.image βA, Finset.univ.image βB,
    Function.extend αA d.e 0, Function.extend βB d.f 0, Function.extend αB d.g 0,
    Function.extend βA d.h 0, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, Nat.zero_le _, Nat.zero_le _, ?_, ?_⟩
  · simp only [Finset.disjoint_left, Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    exact Sum.inr_ne_inl (iφ hb)
  · simp only [Finset.disjoint_left, Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    exact Sum.inr_ne_inl (iψ hb)
  · obtain ⟨p, hp⟩ := inv αA
    obtain ⟨q, hq⟩ := inv βA
    refine tu_of hL (Sum.map p id) (Sum.map q id) ?_
    rintro (x | x) (y | y)
    · change T x.1 y.1 = d.A (p x) (q y)
      rw [hp x, hq y]; exact hT' (.inl _) (.inl _)
    · change Function.extend αA d.e 0 x.1 = d.e (p x)
      rw [hp x, iαA.extend_apply]
    · change Function.extend βA d.h 0 y.1 = d.h (q y)
      rw [hq y, iβA.extend_apply]
    · rfl
  · obtain ⟨p, hp⟩ := inv αB
    obtain ⟨q, hq⟩ := inv βB
    refine tu_of hR (Sum.map p id) (Sum.map q id) ?_
    rintro (x | x) (y | y)
    · change T x.1 y.1 = d.B (p x) (q y)
      rw [hp x, hq y]; exact hT' (.inr _) (.inr _)
    · change Function.extend αB d.g 0 x.1 = d.g (p x)
      rw [hp x, iαB.extend_apply]
    · change Function.extend βB d.f 0 y.1 = d.f (q y)
      rw [hq y, iβB.extend_apply]
    · rfl
  · intro i hi j hj
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hj
    rw [iαA.extend_apply, iβB.extend_apply]; exact hT' (.inl _) (.inr _)
  · intro i hi j hj
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hj
    rw [iαB.extend_apply, iβA.extend_apply]; exact hT' (.inr _) (.inl _)
  · ext i
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hi
      obtain ⟨x, hx⟩ := φ.surjective ⟨i, hi⟩
      rcases x with x | x
      · exact .inl ⟨x, congrArg Subtype.val hx⟩
      · exact .inr ⟨x, congrArg Subtype.val hx⟩
    · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩) <;> exact (φ _).2
  · ext i
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hi
      obtain ⟨x, hx⟩ := ψ.surjective ⟨i, hi⟩
      rcases x with x | x
      · exact .inl ⟨x, congrArg Subtype.val hx⟩
      · exact .inr ⟨x, congrArg Subtype.val hx⟩
    · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩) <;> exact (ψ _).2
  · rw [Finset.card_image_of_injective _ iβA]; simpa using h2A
  · rw [Finset.card_image_of_injective _ iβB]; simpa using h2B

lemma split {k : ℕ} (A B : Finset (Fin k)) (hd : Disjoint A B) (hu : Finset.univ = A ∪ B) :
    ∃ φ : Fin k ≃ Fin A.card ⊕ Fin B.card,
      (∀ a, φ.symm (.inl a) ∈ A) ∧ ∀ b, φ.symm (.inr b) ∈ B := by
  have hB : ∀ x, x ∈ B ↔ ¬ x ∈ A := by
    intro x
    have h1 : x ∈ A ∪ B := hu ▸ Finset.mem_univ x
    have h2 : x ∈ A → x ∉ B := fun h => Finset.disjoint_left.1 hd h
    rw [Finset.mem_union] at h1
    tauto
  let σ : Fin A.card ⊕ Fin B.card ≃ Fin k :=
    (Equiv.sumCongr A.equivFin.symm
      (B.equivFin.symm.trans (Equiv.subtypeEquivRight (fun x => hB x)))).trans (Equiv.sumCompl (· ∈ A))
  refine ⟨σ.symm, fun a => ?_, fun b => ?_⟩
  · exact (A.equivFin.symm a).2
  · exact (B.equivFin.symm b).2

lemma DG_of_good {k n : ℕ} {ρ γ ρ' γ' : Type} {T : Matrix (Fin k) (Fin n) ℤ}
    {K : Matrix ρ γ ℤ} {K' : Matrix ρ' γ' ℤ} {u v : ℤ} (κ : ℕ)
    (H : Good T K K' u v 0 0 2 2 Finset.univ Finset.univ) :
    ∃ d : Decomp k n, d.kind = κ ∧ DG d K K' u v T := by
  obtain ⟨IA, IB, JA, JB, e, f, g, h, H, hI, hJ, -, -, h3, h4⟩ := H
  obtain ⟨φ, hφA, hφB⟩ := split IA IB H.dI hI
  obtain ⟨ψ, hψA, hψB⟩ := split JA JB H.dJ hJ
  refine ⟨{ kind := κ, kA := IA.card, nA := JA.card, kB := IB.card, nB := JB.card
            rows := φ, cols := ψ
            A := fun a b => T (φ.symm (.inl a)) (ψ.symm (.inl b))
            B := fun a b => T (φ.symm (.inr a)) (ψ.symm (.inr b))
            e := fun a => e (φ.symm (.inl a))
            f := fun b => f (ψ.symm (.inr b))
            g := fun a => g (φ.symm (.inr a))
            h := fun b => h (ψ.symm (.inl b)) }, rfl, φ.bijective, ψ.bijective, h3, h4, ?_, ?_, ?_⟩
  · refine tu_of H.left (Sum.map (fun a => ⟨_, hφA a⟩) id) (Sum.map (fun a => ⟨_, hψA a⟩) id) ?_
    rintro (x | x) (y | y) <;> rfl
  · refine tu_of H.right (Sum.map (fun a => ⟨_, hφB a⟩) id) (Sum.map (fun a => ⟨_, hψB a⟩) id) ?_
    rintro (x | x) (y | y) <;> rfl
  · intro i j
    obtain ⟨x, rfl⟩ := φ.symm.surjective i
    obtain ⟨y, rfl⟩ := ψ.symm.surjective j
    simp only [Equiv.apply_symm_apply]
    rcases x with x | x <;> rcases y with y | y
    · rfl
    · exact H.ab _ (hφA x) _ (hψB y)
    · exact H.ba _ (hφB x) _ (hψA y)
    · rfl

lemma extend_DG {k n k' n' : ℕ} {ρ γ ρ' γ' : Type} {T : Matrix (Fin k) (Fin n) ℤ}
    (hT : T.IsTotallyUnimodular) {K : Matrix ρ γ ℤ} {K' : Matrix ρ' γ' ℤ} {u v : ℤ}
    {c : Finset (Fin k) × Finset (Fin n)} (hc : DelReachable T c)
    (eI : Fin k' ≃ {i // i ∈ c.1}) (eJ : Fin n' ≃ {j // j ∈ c.2}) (d : Decomp k' n')
    (H : DG d K K' u v (T.submatrix (fun a => (eI a).1) (fun b => (eJ b).1))) :
    ∃ d' : Decomp k n, d'.kind = d.kind ∧ DG d' K K' u v T :=
  DG_of_good d.kind (good_of_reachable hT hc (good_of_DG eI eJ d H))

abbrev K0 : Matrix (Fin 0) (Fin 0) ℤ := 0
abbrev K2 : Matrix (Fin 0) (Fin 1) ℤ := 0
abbrev K2' : Matrix (Fin 1) (Fin 0) ℤ := 0
abbrev K3 : Matrix (Fin 1) (Fin 2) ℤ := !![0, 1]

section
variable {k n : ℕ} {T : Matrix (Fin k) (Fin n) ℤ} {d : Decomp k n}

lemma DG_one (hd : d.kind = 1) : d.IsSumOf T ↔ DG d K0 K0 0 0 T := by
  unfold Decomp.IsSumOf DG
  simp only [hd, true_and, OfNat.one_ne_ofNat, false_and, or_false]
  refine and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right'
    (and_congr ⟨fun h => ?_, fun h => ?_⟩ (and_congr ⟨fun h => ?_, fun h => ?_⟩ ?_)))))
  · exact tu_of h (Sum.elim id Fin.elim0) (Sum.elim id Fin.elim0)
      (by rintro (x | x) (y | y) <;> first | rfl | exact x.elim0 | exact y.elim0)
  · exact tu_of h .inl .inl fun _ _ => rfl
  · exact tu_of h (Sum.elim id Fin.elim0) (Sum.elim id Fin.elim0)
      (by rintro (x | x) (y | y) <;> first | rfl | exact x.elim0 | exact y.elim0)
  · exact tu_of h .inl .inl fun _ _ => rfl
  · refine forall₂_congr fun i j => ?_
    rcases d.rows i with x | x <;> rcases d.cols j with y | y <;> simp [sum1] <;>
      exact Iff.rfl

lemma DG_two (hd : d.kind = 2) : d.IsSumOf T ↔ DG d K2 K2' 1 0 T := by
  unfold Decomp.IsSumOf DG
  simp only [hd, true_and, OfNat.ofNat_ne_one, Nat.reduceEqDiff, false_and, or_false, false_or]
  refine and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right'
    (and_congr ⟨fun h => ?_, fun h => ?_⟩ (and_congr ⟨fun h => ?_, fun h => ?_⟩ ?_)))))
  · exact tu_of h (Sum.elim id Fin.elim0) id
      (by rintro (x | x) (y | y) <;> first | rfl | exact x.elim0)
  · exact tu_of h .inl id (by rintro x (y | y) <;> rfl)
  · exact tu_of h Sum.swap (Sum.elim id Fin.elim0)
      (by rintro (x | x) (y | y) <;> first | rfl | exact y.elim0)
  · exact tu_of h Sum.swap .inl (by rintro (x | x) y <;> rfl)
  · refine forall₂_congr fun i j => ?_
    rcases d.rows i with x | x <;> rcases d.cols j with y | y <;> simp [sum2, vecMulVec_apply] <;>
      exact Iff.rfl

lemma DG_three (hd : d.kind = 3) : d.IsSumOf T ↔ DG d K3 K3 1 1 T := by
  unfold Decomp.IsSumOf DG
  simp only [hd, true_and, OfNat.ofNat_ne_one, Nat.reduceEqDiff, false_and, false_or]
  refine and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right'
    (and_congr ⟨fun h => ?_, fun h => ?_⟩ (and_congr ⟨fun h => ?_, fun h => ?_⟩ ?_)))))
  · exact tu_of h id id (by rintro (x | x) (y | y) <;> rfl)
  · exact tu_of h id id (by rintro (x | x) (y | y) <;> rfl)
  · exact tu_of h Sum.swap Sum.swap (by rintro (x | x) (y | y) <;> rfl)
  · exact tu_of h Sum.swap Sum.swap (by rintro (x | x) (y | y) <;> rfl)
  · refine forall₂_congr fun i j => ?_
    rcases d.rows i with x | x <;> rcases d.cols j with y | y <;> simp [sum3, vecMulVec_apply] <;>
      exact Iff.rfl

end

end XD
end CongruencyTU

open CongruencyTU

theorem solution :
    ∀ {k n k' n' : ℕ} (T : Matrix (Fin k) (Fin n) ℤ), T.IsTotallyUnimodular →
      ∀ c : Finset (Fin k) × Finset (Fin n), DelReachable T c →
      ∀ (eI : Fin k' ≃ {i // i ∈ c.1}) (eJ : Fin n' ≃ {j // j ∈ c.2}) (d : Decomp k' n'),
        d.IsSumOf (T.submatrix (fun a => (eI a).1) (fun b => (eJ b).1)) →
        ∃ d' : Decomp k n, d'.kind = d.kind ∧ d'.IsSumOf T := by
  intro k n k' n' T hT c hc eI eJ d hd
  have hk : d.kind = 1 ∨ d.kind = 2 ∨ d.kind = 3 := by
    rcases hd.2.2.2.2 with h | h | h
    · exact .inl h.1
    · exact .inr (.inl h.1)
    · exact .inr (.inr h.1)
  rcases hk with hk | hk | hk
  · obtain ⟨d', h1, h2⟩ := XD.extend_DG hT hc eI eJ d ((XD.DG_one hk).1 hd)
    exact ⟨d', h1, (XD.DG_one (h1.trans hk)).2 h2⟩
  · obtain ⟨d', h1, h2⟩ := XD.extend_DG hT hc eI eJ d ((XD.DG_two hk).1 hd)
    exact ⟨d', h1, (XD.DG_two (h1.trans hk)).2 h2⟩
  · obtain ⟨d', h1, h2⟩ := XD.extend_DG hT hc eI eJ d ((XD.DG_three hk).1 hd)
    exact ⟨d', h1, (XD.DG_three (h1.trans hk)).2 h2⟩
