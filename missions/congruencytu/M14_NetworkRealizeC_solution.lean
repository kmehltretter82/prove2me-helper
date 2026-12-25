import Mathlib
import Definitions.Def_CongruencyTU_Network
import Definitions.Def_CongruencyTU_NetworkRealizeC

/-
Proof that `CongruencyTU.NetworkRealizeC.realize` realizes every network matrix
(Lemma 32 of Naegele, Santiago, Zenklusen, arXiv:2109.03148v3).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CongruencyTU.NetworkRealizeC

open Finset
open scoped symmDiff



open Finset

namespace G

section Closure

variable {α : Type*} [DecidableEq α] (dom : Finset α) (adj : α → α → Prop) [DecidableRel adj]

theorem mem_grow (s : Finset α) (y : α) :
    y ∈ grow dom adj s ↔ y ∈ s ∨ (y ∈ dom ∧ ∃ x ∈ s, adj x y) := by
  simp [grow]

theorem subset_grow (s : Finset α) : s ⊆ grow dom adj s :=
  fun y hy => (mem_grow dom adj s y).2 (Or.inl hy)

theorem iter_sound (x : α) (m : ℕ) : ∀ y ∈ (grow dom adj)^[m] {x},
    Relation.ReflTransGen (fun a b => b ∈ dom ∧ adj a b) x y := by
  induction m with
  | zero =>
    intro y hy
    have h : y = x := by simpa using hy
    rw [h]
  | succ m ih =>
    intro y hy
    rw [Function.iterate_succ_apply', mem_grow] at hy
    rcases hy with hy | ⟨hd, z, hz, hzy⟩
    · exact ih y hy
    · exact (ih z hz).tail ⟨hd, hzy⟩

theorem iter_subset (x : α) (m : ℕ) : (grow dom adj)^[m] {x} ⊆ insert x dom := by
  induction m with
  | zero => intro y hy; simpa using Or.inl (by simpa using hy)
  | succ m ih =>
    intro y hy
    rw [Function.iterate_succ_apply', mem_grow] at hy
    rcases hy with hy | ⟨hd, -⟩
    · exact ih hy
    · exact Finset.mem_insert_of_mem hd

theorem mem_iter_self (x : α) (m : ℕ) : x ∈ (grow dom adj)^[m] {x} := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact subset_grow dom adj _ ih

theorem iter_fixed_or_card (x : α) (m : ℕ) :
    grow dom adj ((grow dom adj)^[m] {x}) = (grow dom adj)^[m] {x} ∨
      m + 1 ≤ ((grow dom adj)^[m] {x}).card := by
  induction m with
  | zero => right; simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : grow dom adj ((grow dom adj)^[m] {x}) = (grow dom adj)^[m] {x}
    · left; rw [h, h]
    · right
      have h1 := ih.resolve_left h
      have h2 := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.2 ⟨subset_grow dom adj _, Ne.symm h⟩)
      omega

theorem reach_fixed (x : α) : grow dom adj (reach dom adj x) = reach dom adj x := by
  rcases iter_fixed_or_card dom adj x (dom.card + 1) with h | h
  · exact h
  · have h1 := Finset.card_le_card (iter_subset dom adj x (dom.card + 1))
    have h2 := Finset.card_insert_le x dom
    omega

end Closure

end G

/-- G1: the closure computes reachability inside `dom`. -/
theorem mem_reach_iff {α : Type*} [DecidableEq α] (dom : Finset α) (adj : α → α → Prop)
    [DecidableRel adj] (x y : α) :
    y ∈ reach dom adj x ↔ Relation.ReflTransGen (fun a b => b ∈ dom ∧ adj a b) x y := by
  constructor
  · exact G.iter_sound dom adj x _ y
  · intro h
    induction h with
    | refl => exact G.mem_iter_self dom adj x _
    | tail _ hbc ih =>
      rw [← G.reach_fixed, G.mem_grow]
      exact Or.inr ⟨hbc.1, _, ih, hbc.2⟩

namespace G

section Colour

variable {α : Type*} [DecidableEq α] (l : List α) (E1 E2 : α → α → Prop)
    [DecidableRel E1] [DecidableRel E2]

/-- Connected inside `l`. -/
def Conn (x y : α) : Prop :=
  Relation.ReflTransGen (fun a b => b ∈ l.toFinset ∧ anyAdj E1 E2 a b) x y

theorem conn_symm (hs1 : ∀ x y, E1 x y → E1 y x) (hs2 : ∀ x y, E2 x y → E2 y x)
    {x y : α} (hx : x ∈ l) (h : Conn l E1 E2 x y) : y ∈ l ∧ Conn l E1 E2 y x := by
  unfold Conn at h
  induction h with
  | refl => exact ⟨hx, Relation.ReflTransGen.refl⟩
  | tail _ hbc ih =>
    exact ⟨List.mem_toFinset.1 hbc.1,
      Relation.ReflTransGen.head ⟨List.mem_toFinset.2 ih.1, hbc.2.imp (hs1 _ _) (hs2 _ _)⟩ ih.2⟩

theorem root_some {x : α} (hx : x ∈ l) :
    l.find? (fun y => decide (y ∈ reach l.toFinset (anyAdj E1 E2) x)) = some (root l E1 E2 x) := by
  unfold root
  cases h : l.find? (fun y => decide (y ∈ reach l.toFinset (anyAdj E1 E2) x)) with
  | some r => rfl
  | none =>
    have := List.find?_eq_none.1 h x hx
    exact absurd (decide_eq_true ((mem_reach_iff _ _ _ _).2 Relation.ReflTransGen.refl)) this

theorem root_spec {x : α} (hx : x ∈ l) :
    root l E1 E2 x ∈ l ∧ Conn l E1 E2 x (root l E1 E2 x) := by
  have h := root_some l E1 E2 hx
  have h2 := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, (mem_reach_iff _ _ _ _).1 (of_decide_eq_true h2)⟩

theorem root_eq (hs1 : ∀ x y, E1 x y → E1 y x) (hs2 : ∀ x y, E2 x y → E2 y x)
    {x y : α} (hx : x ∈ l) (h : Conn l E1 E2 x y) : root l E1 E2 x = root l E1 E2 y := by
  obtain ⟨hy, h'⟩ := conn_symm l E1 E2 hs1 hs2 hx h
  have e : reach l.toFinset (anyAdj E1 E2) x = reach l.toFinset (anyAdj E1 E2) y := by
    ext z
    rw [mem_reach_iff, mem_reach_iff]
    exact ⟨fun hz => Relation.ReflTransGen.trans h' hz, fun hz => Relation.ReflTransGen.trans h hz⟩
  have h1 := root_some l E1 E2 hx
  rw [e, root_some l E1 E2 hy] at h1
  exact (Option.some.inj h1).symm

variable (f : α → Bool)
    (hf1 : ∀ x ∈ l, ∀ y ∈ l, E1 x y → f x ≠ f y)
    (hf2 : ∀ x ∈ l, ∀ y ∈ l, E2 x y → f x = f y)

include hf1 hf2

theorem col_sound {r : α} (hr : r ∈ l) {p : α × Bool}
    (h : Relation.ReflTransGen (fun a b => b ∈ l.toFinset ×ˢ (Finset.univ : Finset Bool) ∧
      colAdj E1 E2 a b) (r, false) p) : p.1 ∈ l ∧ p.2 = xor (f p.1) (f r) := by
  induction h with
  | refl => exact ⟨hr, by simp⟩
  | @tail b c _ hbc ih =>
    have hc : c.1 ∈ l := List.mem_toFinset.1 (Finset.mem_product.1 hbc.1).1
    refine ⟨hc, ?_⟩
    rcases hbc.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hf1 _ ih.1 _ hc h1
      rw [h2, ih.2]
      revert this
      cases f b.1 <;> cases f c.1 <;> cases f r <;> simp
    · rw [h2, ih.2, hf2 _ ih.1 _ hc h1]

theorem col_complete {r z : α} (hr : r ∈ l) (h : Conn l E1 E2 r z) :
    z ∈ l ∧ Relation.ReflTransGen (fun a b => b ∈ l.toFinset ×ˢ (Finset.univ : Finset Bool) ∧
      colAdj E1 E2 a b) (r, false) (z, xor (f z) (f r)) := by
  unfold Conn at h
  induction h with
  | refl => exact ⟨hr, by rw [Bool.xor_self]⟩
  | @tail b c _ hbc ih =>
    have hc : c ∈ l := List.mem_toFinset.1 hbc.1
    refine ⟨hc, ih.2.tail ⟨Finset.mem_product.2 ⟨hbc.1, Finset.mem_univ _⟩, ?_⟩⟩
    rcases hbc.2 with h1 | h1
    · refine Or.inl ⟨h1, ?_⟩
      have := hf1 _ ih.1 _ hc h1
      revert this
      change f b ≠ f c → xor (f c) (f r) = !(xor (f b) (f r))
      cases f b <;> cases f c <;> cases f r <;> simp
    · refine Or.inr ⟨h1, ?_⟩
      change xor (f c) (f r) = xor (f b) (f r)
      rw [hf2 _ ih.1 _ hc h1]

theorem twoCol_eq (hs1 : ∀ x y, E1 x y → E1 y x) (hs2 : ∀ x y, E2 x y → E2 y x)
    {z : α} (hz : z ∈ l) : twoCol l E1 E2 z = xor (f z) (f (root l E1 E2 z)) := by
  obtain ⟨hr, hc⟩ := root_spec l E1 E2 hz
  have h1 := (col_complete l E1 E2 f hf1 hf2 hr (conn_symm l E1 E2 hs1 hs2 hz hc).2).2
  unfold twoCol
  rw [Bool.eq_iff_iff, decide_eq_true_iff, mem_reach_iff]
  constructor
  · intro h
    exact (col_sound l E1 E2 f hf1 hf2 hr h).2.symm
  · intro h
    rwa [h] at h1

end Colour

end G

/-- G2: the parity colouring is valid whenever a valid colouring exists. -/
theorem twoCol_spec {α : Type*} [DecidableEq α] (l : List α) (E1 E2 : α → α → Prop)
    [DecidableRel E1] [DecidableRel E2]
    (hs1 : ∀ x y, E1 x y → E1 y x) (hs2 : ∀ x y, E2 x y → E2 y x)
    (f : α → Bool)
    (hf1 : ∀ x ∈ l, ∀ y ∈ l, E1 x y → f x ≠ f y)
    (hf2 : ∀ x ∈ l, ∀ y ∈ l, E2 x y → f x = f y) :
    (∀ x ∈ l, ∀ y ∈ l, E1 x y → twoCol l E1 E2 x ≠ twoCol l E1 E2 y) ∧
    (∀ x ∈ l, ∀ y ∈ l, E2 x y → twoCol l E1 E2 x = twoCol l E1 E2 y) := by
  have key : ∀ x ∈ l, ∀ y ∈ l, anyAdj E1 E2 x y → root l E1 E2 x = root l E1 E2 y :=
    fun x hx y hy h => G.root_eq l E1 E2 hs1 hs2 hx
      (Relation.ReflTransGen.single ⟨List.mem_toFinset.2 hy, h⟩)
  constructor
  · intro x hx y hy h
    rw [G.twoCol_eq l E1 E2 f hf1 hf2 hs1 hs2 hx, G.twoCol_eq l E1 E2 f hf1 hf2 hs1 hs2 hy,
      key x hx y hy (Or.inl h)]
    exact fun e => hf1 x hx y hy h (by simpa using e)
  · intro x hx y hy h
    rw [G.twoCol_eq l E1 E2 f hf1 hf2 hs1 hs2 hx, G.twoCol_eq l E1 E2 f hf1 hf2 hs1 hs2 hy,
      key x hx y hy (Or.inr h), hf2 x hx y hy h]


variable {U A : Type*} [LinearOrder U] [Fintype A]

structure Realizes (M : U → A → ℤ) (S : Finset U) (V : Finset (Finset U)) : Prop where
  nonempty : V.Nonempty
  card_le : V.card ≤ S.card + 1
  sub : ∀ v ∈ V, v ⊆ S
  edge : ∀ r ∈ S, ∃ t, IsTail V r t
  col : ∀ a, ∃ P ∈ V, ∃ Q ∈ V, Rep M S a P Q

variable {M : U → A → ℤ} {S T : Finset U} {V : Finset (Finset U)}

/-! ### Contraction -/

lemma Realizes.erase (h : Realizes M S V) {r : U} (hr : r ∈ S) :
    Realizes M (S.erase r) (V.image (fun v => v.erase r)) ∧
      (V.image (fun v => v.erase r)).card < V.card := by
  obtain ⟨t, ht, hrt, hrt'⟩ := h.edge r hr
  have hlt : (V.image (fun v => v.erase r)).card < V.card := by
    have h1 : V.image (fun v => v.erase r) = (V.erase (insert r t)).image (fun v => v.erase r) := by
      apply Subset.antisymm
      · intro w hw
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
        by_cases hvt : v = insert r t
        · subst hvt
          refine mem_image.2 ⟨t, mem_erase.2 ⟨?_, ht⟩, ?_⟩
          · intro e
            exact hrt (e ▸ mem_insert_self r t)
          · rw [erase_insert hrt, erase_eq_of_notMem hrt]
        · exact mem_image.2 ⟨v, mem_erase.2 ⟨hvt, hv⟩, rfl⟩
      · exact image_subset_image (erase_subset _ _)
    calc (V.image (fun v => v.erase r)).card
        ≤ (V.erase (insert r t)).card := h1 ▸ card_image_le
      _ < V.card := card_erase_lt_of_mem hrt'
  refine ⟨⟨h.nonempty.image _, ?_, ?_, ?_, ?_⟩, hlt⟩
  · have h2 := h.card_le
    have h3 := card_erase_add_one hr
    omega
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
    exact erase_subset_erase r (h.sub w hw)
  · intro s hs
    obtain ⟨hsr, hsS⟩ := mem_erase.1 hs
    obtain ⟨u, hu, hsu, hsu'⟩ := h.edge s hsS
    refine ⟨u.erase r, mem_image_of_mem _ hu, fun hc => hsu (mem_of_mem_erase hc), ?_⟩
    have : insert s (u.erase r) = (insert s u).erase r := by
      rw [erase_insert_of_ne hsr]
    rw [this]
    exact mem_image_of_mem _ hsu'
  · intro a
    obtain ⟨P, hP, Q, hQ, hr⟩ := h.col a
    refine ⟨P.erase r, mem_image_of_mem _ hP, Q.erase r, mem_image_of_mem _ hQ, ?_⟩
    intro s hs
    obtain ⟨hsr, hsS⟩ := mem_erase.1 hs
    rw [hr s hsS]
    simp [ent, hsr]

lemma Realizes.contract (h : Realizes M S V) (hT : T ⊆ S) :
    Realizes M T (V.image (fun v => v ∩ T)) := by
  induction hn : (S \ T).card generalizing S V with
  | zero =>
    have hST : S = T := Subset.antisymm (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hn)) hT
    subst hST
    have : V.image (fun v => v ∩ S) = V := by
      conv_rhs => rw [← image_id (s := V)]
      exact image_congr (fun v hv => inter_eq_left.2 (h.sub v hv))
    rwa [this]
  | succ n ih =>
    obtain ⟨r, hr⟩ := card_pos.1 (show 0 < (S \ T).card by omega)
    obtain ⟨hrS, hrT⟩ := mem_sdiff.1 hr
    have h' := (h.erase hrS).1
    have hT' : T ⊆ S.erase r := fun x hx => mem_erase.2 ⟨fun e => hrT (e ▸ hx), hT hx⟩
    have hn' : (S.erase r \ T).card = n := by
      have : S.erase r \ T = (S \ T).erase r := by
        ext x
        simp only [mem_sdiff, mem_erase]
        tauto
      rw [this, card_erase_of_mem hr, hn]
      omega
    have := ih h' hT' hn'
    have e : (V.image (fun v => v.erase r)).image (fun v => v ∩ T) = V.image (fun v => v ∩ T) := by
      rw [image_image]
      refine image_congr (fun v _ => ?_)
      ext x
      simp only [Function.comp, mem_inter, mem_erase]
      constructor
      · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨fun e => hrT (e ▸ h2), h1⟩, h2⟩
    rwa [e] at this

lemma Realizes.lt_card (h : Realizes M S V) : S.card < V.card := by
  induction hn : S.card generalizing S V with
  | zero => exact card_pos.2 h.nonempty
  | succ n ih =>
    obtain ⟨r, hr⟩ := card_pos.1 (show 0 < S.card by omega)
    obtain ⟨h', hlt⟩ := h.erase hr
    have := ih h' (by rw [card_erase_of_mem hr, hn]; omega)
    omega

lemma Realizes.tail_unique (h : Realizes M S V) {r : U} (hr : r ∈ S) {t t' : Finset U}
    (ht : IsTail V r t) (ht' : IsTail V r t') : t = t' := by
  by_contra hne
  have h1 := (h.erase hr).1.lt_card
  have hsub : V.image (fun v => v.erase r)
      ⊆ ((V.erase (insert r t)).erase (insert r t')).image (fun v => v.erase r) := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
    have key : ∀ s, IsTail V r s → insert r t ≠ s ∧ insert r t' ≠ s → True := fun _ _ _ => trivial
    have mem : ∀ s, IsTail V r s →
        s ∈ (V.erase (insert r t)).erase (insert r t') := by
      intro s hs
      refine mem_erase.2 ⟨?_, mem_erase.2 ⟨?_, hs.1⟩⟩
      · intro e; exact hs.2.1 (e ▸ mem_insert_self r t')
      · intro e; exact hs.2.1 (e ▸ mem_insert_self r t)
    by_cases hv1 : v = insert r t
    · refine mem_image.2 ⟨t, mem t ht, ?_⟩
      rw [hv1, erase_insert ht.2.1, erase_eq_of_notMem ht.2.1]
    by_cases hv2 : v = insert r t'
    · refine mem_image.2 ⟨t', mem t' ht', ?_⟩
      rw [hv2, erase_insert ht'.2.1, erase_eq_of_notMem ht'.2.1]
    exact mem_image.2 ⟨v, mem_erase.2 ⟨hv2, mem_erase.2 ⟨hv1, hv⟩⟩, rfl⟩
  have hdiff : insert r t' ≠ insert r t := by
    intro e
    apply hne
    rw [← erase_insert ht.2.1, ← erase_insert ht'.2.1, e]
  have m1 : insert r t' ∈ V.erase (insert r t) := mem_erase.2 ⟨hdiff, ht'.2.2⟩
  have c1 := card_erase_add_one m1
  have c2 := card_erase_add_one ht.2.2
  have c3 := (card_le_card hsub).trans card_image_le
  have c4 := h.card_le
  have c5 := card_erase_add_one hr
  omega

lemma Realizes.isTail_tl (h : Realizes M S V) {r : U} (hr : r ∈ S) : IsTail V r (tl V r) := by
  obtain ⟨t, ht⟩ := h.edge r hr
  have hs : ((fl V).find? (fun t => decide (IsTail V r t))).isSome := by
    rw [List.find?_isSome]
    exact ⟨t, by simpa [fl] using ht.1, by simpa using ht⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
  have := List.find?_some hx
  unfold tl
  rw [hx]
  simpa using this

lemma Realizes.tl_eq (h : Realizes M S V) {r : U} (hr : r ∈ S) {t : Finset U}
    (ht : IsTail V r t) : tl V r = t :=
  h.tail_unique hr (h.isTail_tl hr) ht

/-! ### The quadrant lemma and its consequences -/

lemma Realizes.quad (h : Realizes M S V) {u r : U} (hu : u ∈ S) (hr : r ∈ S) (hur : u ≠ r)
    {v : Finset U} (hv : v ∈ V) (hne : ¬(u ∈ v ↔ u ∈ tl V r)) : (r ∈ v ↔ r ∈ tl V u) := by
  have hT : ({u, r} : Finset U) ⊆ S := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact hu
    · rw [mem_singleton.1 hx]; exact hr
  have hc := h.contract hT
  have hcard : (V.image (fun v => v ∩ {u, r})).card ≤ 3 := by
    have := hc.card_le
    rwa [card_pair hur] at this
  obtain ⟨-, hu1, hu2⟩ := h.isTail_tl hu
  obtain ⟨-, hr1, hr2⟩ := h.isTail_tl hr
  have hu0 := (h.isTail_tl hu).1
  have hr0 := (h.isTail_tl hr).1
  by_contra hcon
  have nd : ({(tl V u) ∩ {u, r}, (insert u (tl V u)) ∩ {u, r}, v ∩ {u, r}} : Finset (Finset U))
      ⊆ V.image (fun v => v ∩ {u, r}) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_image_of_mem _ hu0
    · exact mem_image_of_mem _ hu2
    · exact mem_image_of_mem _ hv
  -- the vertex of the edge of `r` which is not among the first three
  set w := if r ∈ tl V u then tl V r else insert r (tl V r) with hw
  have hwV : w ∈ V := by
    rw [hw]; split <;> assumption
  have hwu : (u ∈ w ↔ u ∈ tl V r) := by
    rw [hw]; split
    · rfl
    · simp [hur]
  have hwr : ¬(r ∈ w ↔ r ∈ tl V u) := by
    rw [hw]; split
    · rename_i hb; simp [hr1, hb]
    · rename_i hb; simp [hb]
  have dist : ∀ x y : Finset U, ¬(u ∈ x ↔ u ∈ y) ∨ ¬(r ∈ x ↔ r ∈ y) →
      x ∩ {u, r} ≠ y ∩ {u, r} := by
    intro x y hxy e
    rcases hxy with h1 | h1
    · apply h1
      have := Finset.ext_iff.1 e u
      simpa using this
    · apply h1
      have := Finset.ext_iff.1 e r
      simpa using this
  have hru : r ≠ u := hur.symm
  have d12 : (tl V u) ∩ {u, r} ≠ (insert u (tl V u)) ∩ {u, r} :=
    dist _ _ (Or.inl (by simp [hu1]))
  have d13 : (tl V u) ∩ {u, r} ≠ v ∩ {u, r} :=
    dist _ _ (Or.inr (fun e => hcon e.symm))
  have d23 : (insert u (tl V u)) ∩ {u, r} ≠ v ∩ {u, r} :=
    dist _ _ (Or.inr (fun e => hcon (by simpa [hru] using e.symm)))
  have d1 : w ∩ {u, r} ≠ (tl V u) ∩ {u, r} := dist _ _ (Or.inr hwr)
  have d2 : w ∩ {u, r} ≠ (insert u (tl V u)) ∩ {u, r} :=
    dist _ _ (Or.inr (by simpa [hru] using hwr))
  have d3 : w ∩ {u, r} ≠ v ∩ {u, r} :=
    dist _ _ (Or.inl (fun e => hne (e.symm.trans hwu)))
  have four : ({w ∩ {u, r}, (tl V u) ∩ {u, r}, (insert u (tl V u)) ∩ {u, r}, v ∩ {u, r}}
      : Finset (Finset U)).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simpa only [mem_singleton] using d23
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨d12, d13⟩
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1, d2, d3⟩
  have sub4 : ({w ∩ {u, r}, (tl V u) ∩ {u, r}, (insert u (tl V u)) ∩ {u, r}, v ∩ {u, r}}
      : Finset (Finset U)) ⊆ V.image (fun x => x ∩ {u, r}) := by
    intro x hx
    rcases mem_insert.1 hx with hx | hx
    · exact mem_image.2 ⟨w, hwV, hx.symm⟩
    · exact nd hx
  have le4 := card_le_card sub4
  rw [four] at le4
  exact absurd (le4.trans hcard) (by decide)

lemma ent_eq_zero {P Q : Finset U} {r : U} : ent P Q r = 0 ↔ (r ∈ P ↔ r ∈ Q) := by
  unfold ent
  by_cases h1 : r ∈ P <;> by_cases h2 : r ∈ Q <;> simp [h1, h2]

/-- Statement (Z) of the notes. -/
lemma Realizes.zcol (h : Realizes M S V) {u w : U} (hu : u ∈ S) (hw : w ∈ S) {a : A}
    {P Q : Finset U} (hP : P ∈ V) (hQ : Q ∈ V) (hrep : Rep M S a P Q)
    (h0 : M u a = 0) (h1 : M w a ≠ 0) : (u ∈ P ↔ u ∈ tl V w) ∧ (u ∈ Q ↔ u ∈ tl V w) := by
  have hwu : w ≠ u := by
    rintro rfl; exact h1 h0
  have hPQ : (u ∈ P ↔ u ∈ Q) := ent_eq_zero.1 (by rw [← hrep u hu]; exact h0)
  have hd : ¬(w ∈ P ↔ w ∈ Q) := by
    intro e
    exact h1 (by rw [hrep w hw]; exact ent_eq_zero.2 e)
  have : ∃ v ∈ V, ¬(w ∈ v ↔ w ∈ tl V u) ∧ (u ∈ v ↔ u ∈ P) := by
    by_cases c : (w ∈ P ↔ w ∈ tl V u)
    · exact ⟨Q, hQ, fun e => hd (c.trans e.symm), hPQ.symm⟩
    · exact ⟨P, hP, c, Iff.rfl⟩
  obtain ⟨v, hv, hvw, hvu⟩ := this
  have := h.quad hw hu hwu hv hvw
  exact ⟨hvu.symm.trans this, hPQ.symm.trans (hvu.symm.trans this)⟩

/-! ### Reversal -/

lemma Realizes.reverse (h : Realizes M S V) :
    Realizes M S (V.image (fun v => S \ v)) := by
  refine ⟨h.nonempty.image _, card_image_le.trans h.card_le, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨w, -, rfl⟩ := mem_image.1 hv
    exact sdiff_subset
  · intro r hr
    obtain ⟨t, ht, hrt, hrt'⟩ := h.edge r hr
    refine ⟨S \ insert r t, mem_image_of_mem _ hrt', by simp, ?_⟩
    have : insert r (S \ insert r t) = S \ t := by
      ext x
      simp only [mem_insert, mem_sdiff, not_or]
      by_cases hx : x = r
      · subst hx; simp [hr, hrt]
      · simp [hx]
    rw [this]
    exact mem_image_of_mem _ ht
  · intro a
    obtain ⟨P, hP, Q, hQ, hr⟩ := h.col a
    refine ⟨S \ Q, mem_image_of_mem _ hQ, S \ P, mem_image_of_mem _ hP, ?_⟩
    intro r hrS
    rw [hr r hrS]
    unfold ent
    by_cases h1 : r ∈ P <;> by_cases h2 : r ∈ Q <;> simp [h1, h2, hrS]

/-! ### Classes -/

variable {u : U}

lemma link_symm {r s : U} (h : Link M S u r s) : Link M S u s r := by
  obtain ⟨h1, h2, a, h3, h4, h5⟩ := h
  exact ⟨h2, h1, a, h3, h5, h4⟩

lemma reach_symm {r s : U} (h : Relation.ReflTransGen (Link M S u) r s) :
    Relation.ReflTransGen (Link M S u) s r := by
  induction h with
  | refl => exact .refl
  | tail _ h2 ih => exact .head (link_symm h2) ih

lemma mem_cls {r s : U} :
    s ∈ cls M S u r ↔ s ∈ S.erase u ∧ Relation.ReflTransGen (Link M S u) r s := by
  have e : (fun a b => b ∈ S.erase u ∧ Link M S u a b) = Link M S u :=
    funext₂ fun a b => propext ⟨fun h => h.2, fun h => ⟨h.2.1, h⟩⟩
  rw [cls, Finset.mem_filter, mem_reach_iff, e]

lemma self_mem_cls {r : U} (hr : r ∈ S.erase u) : r ∈ cls M S u r :=
  mem_cls.2 ⟨hr, .refl⟩

lemma cls_eq_of_mem {r s : U} (h : s ∈ cls M S u r) : cls M S u s = cls M S u r := by
  obtain ⟨-, h2⟩ := mem_cls.1 h
  ext x
  rw [mem_cls, mem_cls]
  exact and_congr_right (fun _ => ⟨fun h3 => h2.trans h3, fun h3 => (reach_symm h2).trans h3⟩)

lemma of_mem_classes {J : Finset U} (hJ : J ∈ classes M S u) :
    (∃ r ∈ J, J = cls M S u r) ∧ J ⊆ S.erase u := by
  obtain ⟨r, hr, rfl⟩ := mem_image.1 hJ
  exact ⟨⟨r, self_mem_cls hr, rfl⟩, fun _ hx => (mem_cls.1 hx).1⟩

lemma class_eq {J : Finset U} (hJ : J ∈ classes M S u) {r : U} (hr : r ∈ J) :
    J = cls M S u r := by
  obtain ⟨⟨x, -, e⟩, -⟩ := of_mem_classes hJ
  subst e
  exact (cls_eq_of_mem hr).symm

lemma class_nonempty {J : Finset U} (hJ : J ∈ classes M S u) : J.Nonempty := by
  obtain ⟨⟨r, hr, -⟩, -⟩ := of_mem_classes hJ
  exact ⟨r, hr⟩

lemma class_disjoint {I J : Finset U} (hI : I ∈ classes M S u) (hJ : J ∈ classes M S u)
    {r : U} (h1 : r ∈ I) (h2 : r ∈ J) : I = J := by
  rw [class_eq hI h1, class_eq hJ h2]

/-- A column with `M u a = 0` which is nonzero on a class is zero on the other rows. -/
lemma class_closed {J : Finset U} (hJ : J ∈ classes M S u) {a : A} (h0 : M u a = 0)
    {s : U} (hs : s ∈ J) (hsa : M s a ≠ 0) {r : U} (hr : r ∈ S.erase u) (hra : M r a ≠ 0) :
    r ∈ J := by
  have e := class_eq hJ hs
  have hsS := (of_mem_classes hJ).2 hs
  rw [e, mem_cls]
  exact ⟨hr, .single ⟨hsS, hr, a, h0, hsa, hra⟩⟩

/-- A function of the rows which is invariant under links is constant on each class. -/
lemma class_const {J : Finset U} (hJ : J ∈ classes M S u) (p : U → Prop)
    (step : ∀ x ∈ J, ∀ y ∈ J, Link M S u x y → (p x ↔ p y))
    {x y : U} (hx : x ∈ J) (hy : y ∈ J) : (p x ↔ p y) := by
  have e := class_eq hJ hx
  have hy' : y ∈ cls M S u x := e ▸ hy
  obtain ⟨-, hr⟩ := mem_cls.1 hy'
  have : ∀ z, Relation.ReflTransGen (Link M S u) x z → z ∈ J ∧ (p x ↔ p z) := by
    intro z hz
    induction hz with
    | refl => exact ⟨hx, Iff.rfl⟩
    | tail _ h2 ih =>
      obtain ⟨hb, hp⟩ := ih
      rename_i b c _
      have hc := h2.2.1
      have hcJ : c ∈ J := by
        rw [e, mem_cls]
        have hb' := e ▸ hb
        exact ⟨hc, (mem_cls.1 hb').2.tail h2⟩
      exact ⟨hcJ, hp.trans (step _ hb _ hcJ h2)⟩
  exact (this y hr).2

/-- (N1) and its companion: the bit `r` of the edges of a class not containing `r` is constant. -/
lemma Realizes.bit_const (h : Realizes M S V) (hu : u ∈ S) {J : Finset U}
    (hJ : J ∈ classes M S u) {r : U} (hr : r ∈ S) (hrJ : r ∉ J)
    {x y : U} (hx : x ∈ J) (hy : y ∈ J) : (r ∈ tl V x ↔ r ∈ tl V y) := by
  refine class_const hJ (fun x => r ∈ tl V x) ?_ hx hy
  rintro x hx y hy ⟨hxS, hyS, a, h0, hxa, hya⟩
  obtain ⟨P, hP, Q, hQ, hrep⟩ := h.col a
  have hra : M r a = 0 := by
    by_cases hru : r = u
    · rw [hru]; exact h0
    by_contra hne
    exact hrJ (class_closed hJ h0 hx hxa (mem_erase.2 ⟨hru, hr⟩) hne)
  have z1 := h.zcol hr (mem_of_mem_erase hxS) hP hQ hrep hra hxa
  have z2 := h.zcol hr (mem_of_mem_erase hyS) hP hQ hrep hra hya
  exact z1.1.symm.trans z2.1

lemma u_notMem_class {J : Finset U} (hJ : J ∈ classes M S u) : u ∉ J :=
  fun h => (mem_erase.1 ((of_mem_classes hJ).2 h)).1 rfl

lemma class_sub {J : Finset U} (hJ : J ∈ classes M S u) : J ⊆ S :=
  (of_mem_classes hJ).2.trans (erase_subset _ _)

/-! ### Hitting, hanging, nesting -/

open Classical in
/-- Given the side `σ` of a column's end `E`, the product `M u a * M r a`. -/
lemma prod_eq {a : A} {E F : Finset U} {σ : Prop} [Decidable σ] {r : U}
    (hrep : Rep M S a E F ∨ Rep M S a F E) (hu : u ∈ S) (hr : r ∈ S)
    (hE : u ∈ E ↔ σ) (hF : u ∈ F ↔ ¬σ) :
    M u a = (if σ then 1 else -1) * (if (Rep M S a F E) then 1 else -1) ∧
      M u a * M r a = (if σ then 1 else -1) * ent F E r := by
  by_cases c : Rep M S a F E
  · rw [if_pos c, c u hu, c r hr]
    unfold ent
    by_cases s : σ <;> simp [s, hE, hF]
  · have c' : Rep M S a E F := hrep.resolve_right c
    rw [if_neg c, c' u hu, c' r hr]
    unfold ent
    by_cases s : σ <;> simp [s, hE, hF]

/-- The ends of a column which is nonzero in row `u`, sorted by their `u`-bit. -/
lemma Realizes.sides (h : Realizes M S V) (hu : u ∈ S) {a : A} (ha : M u a ≠ 0)
    (σ : Prop) :
    ∃ E ∈ V, ∃ F ∈ V, (Rep M S a E F ∨ Rep M S a F E) ∧ (u ∈ E ↔ σ) ∧ (u ∈ F ↔ ¬σ) := by
  obtain ⟨P, hP, Q, hQ, hrep⟩ := h.col a
  have hd : ¬(u ∈ P ↔ u ∈ Q) := fun e => ha (by rw [hrep u hu]; exact ent_eq_zero.2 e)
  by_cases c : (u ∈ P ↔ σ)
  · refine ⟨P, hP, Q, hQ, Or.inl hrep, c, ?_⟩
    by_cases hq : u ∈ Q <;> by_cases hp : u ∈ P <;> by_cases s : σ <;> simp_all
  · refine ⟨Q, hQ, P, hP, Or.inr hrep, ?_, ?_⟩
    · by_cases hq : u ∈ Q <;> by_cases hp : u ∈ P <;> by_cases s : σ <;> simp_all
    · by_cases hq : u ∈ Q <;> by_cases hp : u ∈ P <;> by_cases s : σ <;> simp_all

/-- (N2): classes on the same side are nested. -/
lemma Realizes.nested (h : Realizes M S V) (hu : u ∈ S) {I J : Finset U}
    (hI : I ∈ classes M S u) (hJ : J ∈ classes M S u) (hIJ : I ≠ J)
    (side : ∀ r ∈ I, ∀ s ∈ J, (u ∈ tl V r ↔ u ∈ tl V s)) :
    Hangs M u J I ∨ Hangs M u I J := by
  have main : ∀ I J : Finset U, I ∈ classes M S u → J ∈ classes M S u → I ≠ J →
      (∀ r ∈ I, ∀ s ∈ J, (u ∈ tl V r ↔ u ∈ tl V s)) →
      (∀ s ∈ J, ∀ r ∈ I, (s ∈ tl V r ↔ s ∈ tl V u)) → Hangs M u J I := by
    intro I J hI hJ hIJ side hyp a b ha hb r hr
    have hrS := class_sub hI hr
    have hrJ : r ∉ J := fun c => hIJ (class_disjoint hI hJ hr c)
    have hur : u ≠ r := fun e => u_notMem_class hI (e ▸ hr)
    obtain ⟨s0, hs0⟩ := class_nonempty hJ
    have val : ∀ a, Hits M u J a → M u a * M r a =
        (if (u ∈ tl V r) then 1 else -1) *
          ((if r ∈ tl V s0 then 1 else 0) - (if r ∈ tl V u then 1 else 0)) := by
      intro a ⟨hua, s, hs, hsa⟩
      have hsS := class_sub hJ hs
      have hus : u ≠ s := fun e => u_notMem_class hJ (e ▸ hs)
      have hsr : s ≠ r := fun e => hrJ (e ▸ hs)
      obtain ⟨E, hE, F, hF, hrep, huE, huF⟩ := h.sides hu hua (u ∈ tl V r)
      have hFs : (s ∈ F ↔ s ∈ tl V u) :=
        h.quad hu hsS hus hF (fun e => by
          have := e.trans (side r hr s hs).symm
          exact iff_not_self (this.symm.trans huF))
      have hEF : ¬(s ∈ E ↔ s ∈ F) := by
        intro e
        apply hsa
        rcases hrep with c | c
        · rw [c s hsS]; exact ent_eq_zero.2 e
        · rw [c s hsS]; exact ent_eq_zero.2 e.symm
      have hEr : (r ∈ E ↔ r ∈ tl V s) :=
        h.quad hsS hrS hsr hE (fun e => hEF ((e.trans (hyp s hs r hr)).trans hFs.symm))
      have hFr : (r ∈ F ↔ r ∈ tl V u) :=
        h.quad hu hrS hur hF (fun e => iff_not_self (e.symm.trans huF))
      have hs0' : (r ∈ tl V s ↔ r ∈ tl V s0) := h.bit_const hu hJ hrS hrJ hs hs0
      rw [(prod_eq (σ := u ∈ tl V r) hrep hu hrS huE huF).2]
      unfold ent
      simp only [hEr.trans hs0', hFr]
    rw [val a ha, val b hb]
  by_cases c1 : ∀ s ∈ J, ∀ r ∈ I, (s ∈ tl V r ↔ s ∈ tl V u)
  · exact Or.inl (main I J hI hJ hIJ side c1)
  by_cases c2 : ∀ r ∈ I, ∀ s ∈ J, (r ∈ tl V s ↔ r ∈ tl V u)
  · exact Or.inr (main J I hJ hI hIJ.symm (fun r hr s hs => (side s hs r hr).symm) c2)
  exfalso
  push Not at c1 c2
  obtain ⟨s, hs, r, hr, h1⟩ := c1
  obtain ⟨r', hr', s', hs', h2⟩ := c2
  have hsI : s ∉ I := fun c => hIJ (class_disjoint hI hJ c hs)
  have hr'J : r' ∉ J := fun c => hIJ (class_disjoint hI hJ hr' c)
  have hsS := class_sub hJ hs
  have hr'S := class_sub hI hr'
  have e1 : (s ∈ tl V r ↔ s ∈ tl V r') := h.bit_const hu hI hsS hsI hr hr'
  have e2 : (r' ∈ tl V s' ↔ r' ∈ tl V s) := h.bit_const hu hJ hr'S hr'J hs' hs
  have hr's : r' ≠ s := fun e => hr'J (e ▸ hs)
  have htu := (h.isTail_tl hu).1
  have n2 : ¬(r' ∈ tl V u ↔ r' ∈ tl V s) := by
    intro e
    have e' := e.trans e2.symm
    rcases h2 with ⟨a, b⟩ | ⟨a, b⟩
    · exact b (e'.mpr a)
    · exact a (e'.mp b)
  have q := h.quad hr'S hsS hr's htu n2
  have n1 : ¬(s ∈ tl V r' ↔ s ∈ tl V u) := by
    intro e
    have e' := e1.trans e
    rcases h1 with ⟨a, b⟩ | ⟨a, b⟩
    · exact b (e'.mp a)
    · exact a (e'.mpr b)
  exact n1 q.symm

/-- (Order): among nested classes, the one with the smaller key hangs on the other. -/
lemma hangs_of_key {I J : Finset U} (hn : Hangs M u J I ∨ Hangs M u I J)
    (hk : key M u J ≤ key M u I) : Hangs M u J I := by
  classical
  rcases hn with h | h
  · exact h
  by_cases c : ∃ a, Hits M u I a ∧ Hits M u J a
  swap
  · intro a b ha hb r hr
    have z : ∀ a, Hits M u J a → M r a = 0 := by
      intro a ha
      by_contra hne
      exact c ⟨a, ⟨ha.1, r, hr, hne⟩, ha⟩
    rw [z a ha, z b hb, mul_zero, mul_zero]
  obtain ⟨a0, hI0, hJ0⟩ := c
  obtain ⟨-, r0, hr0, hr0a⟩ := hJ0
  have sub : univ.filter (Hits M u I) ⊆ univ.filter (Hits M u J) := by
    intro a ha
    have haI : Hits M u I a := (mem_filter.1 ha).2
    refine mem_filter.2 ⟨mem_univ _, haI.1, r0, hr0, ?_⟩
    have e := h a0 a hI0 haI r0 hr0
    intro z
    rw [z, mul_zero] at e
    rcases mul_eq_zero.1 e with x | x
    · exact hI0.1 x
    · exact hr0a x
  unfold key at hk
  have hle : (univ.filter (Hits M u J)).card ≤ (univ.filter (Hits M u I)).card := by
    split_ifs at hk <;> omega
  have eq := eq_of_subset_of_card_le sub hle
  have iff : ∀ a, Hits M u I a ↔ Hits M u J a := by
    intro a
    have := Finset.ext_iff.1 eq a
    simpa using this
  have hJJ : Hangs M u J J := fun a b ha hb r hr => h a b ((iff a).2 ha) ((iff b).2 hb) r hr
  have hII : Hangs M u I I := by
    rw [eq, if_pos hJJ] at hk
    by_contra hc
    rw [if_neg hc] at hk
    omega
  exact fun a b ha hb r hr => hII a b ((iff a).2 ha) ((iff b).2 hb) r hr

/-! ### The split case: attaching a class -/

lemma Realizes.exists_goodCol (h : Realizes M S V) (hu : u ∈ S) : ∃ σ, GoodCol M S u σ := by
  refine ⟨fun J => ∃ r ∈ J, u ∈ tl V r, ?_⟩
  intro I hI J hJ hIJ hs
  have val : ∀ K ∈ classes M S u, ∀ r ∈ K, ((∃ r ∈ K, u ∈ tl V r) ↔ u ∈ tl V r) := by
    intro K hK r hr
    constructor
    · rintro ⟨x, hx, hxu⟩
      exact (h.bit_const hu hK hu (u_notMem_class hK) hx hr).1 hxu
    · exact fun x => ⟨r, hr, x⟩
  exact h.nested hu hI hJ hIJ
    (fun r hr s hs' => (val I hI r hr).symm.trans (hs.trans (val J hJ s hs')))

lemma qC_spec {M : U → A → ℤ} {u : U} {T C : Finset U} {σ : Bool} {V : Finset (Finset U)}
    (hq : ∃ q, QGood M u T C V (σ = true) q) : QGood M u T C V (σ = true) (qC M u T C σ V) := by
  obtain ⟨q, hq⟩ := hq
  have hs : ((fl V).find? (fun q => decide (QGood M u T C V (σ = true) q))).isSome := by
    rw [List.find?_isSome]
    exact ⟨q, by simpa [fl] using hq.1, by simpa using hq⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
  have := List.find?_some hx
  unfold qC
  rw [hx]
  simpa using this

lemma attach_spec (M : U → A → ℤ) (u : U) (T C : Finset U) (σ : Bool)
    (V X : Finset (Finset U))
    (hV : Realizes M T V) (hX : Realizes M (insert u C) X)
    (huT : u ∈ T) (huC : u ∉ C) (hTC : Disjoint T C)
    (hside : ∀ r ∈ C, ∀ s ∈ C, (u ∈ tl X r ↔ u ∈ tl X s))
    (hzero : ∀ a, M u a = 0 → (∃ s ∈ C, M s a ≠ 0) → ∀ r ∈ T, M r a = 0)
    (hq : ∃ q, QGood M u T C V (σ = true) q) :
    Realizes M (T ∪ C) (attach M u T C σ V X) ∧
      (∀ r ∈ T, ∀ t, IsTail V r t → ∃ t', IsTail (attach M u T C σ V X) r t' ∧ (u ∈ t' ↔ u ∈ t)) ∧
      (∀ r ∈ C, ∃ t', IsTail (attach M u T C σ V X) r t' ∧ (u ∈ t' ↔ σ = true)) := by
  classical
  have huS : u ∈ insert u C := mem_insert_self _ _
  have hCS : C ⊆ insert u C := subset_insert _ _
  -- orient the realization of `insert u C`
  obtain ⟨X', hX'def, hX', hX'side⟩ : ∃ X' : Finset (Finset U),
      X' = (if (∀ r ∈ C, (u ∈ tl X r ↔ σ = true)) then X else X.image (fun v => insert u C \ v)) ∧
        Realizes M (insert u C) X' ∧ ∀ r ∈ C, (u ∈ tl X' r ↔ σ = true) := by
    refine ⟨_, rfl, ?_⟩
    split_ifs with c
    · exact ⟨hX, c⟩
    refine ⟨hX.reverse, fun r hr => ?_⟩
    push Not at c
    obtain ⟨s, hs, hsσ⟩ := c
    have hrS := hCS hr
    have ht := hX.isTail_tl hrS
    have ht' : IsTail (X.image (fun v => insert u C \ v)) r (insert u C \ insert r (tl X r)) := by
      refine ⟨mem_image_of_mem _ ht.2.2, by simp, ?_⟩
      have : insert r (insert u C \ insert r (tl X r)) = insert u C \ tl X r := by
        ext x
        rw [mem_insert, mem_sdiff, mem_sdiff]
        by_cases hx : x = r
        · subst hx
          exact ⟨fun _ => ⟨hrS, ht.2.1⟩, fun _ => Or.inl rfl⟩
        · simp [hx]
      rw [this]
      exact mem_image_of_mem _ ht.1
    rw [hX.reverse.tl_eq hrS ht']
    have hur : u ≠ r := fun e => huC (e ▸ hr)
    have e : (u ∈ tl X r ↔ u ∈ tl X s) := hside r hr s hs
    simp only [mem_sdiff, huS, true_and, mem_insert, hur, false_or]
    rcases hsσ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun x => absurd (e.2 h1) x, fun x => absurd x h2⟩
    · exact ⟨fun _ => h2, fun _ x => h1 (e.1 x)⟩
  set ρ := tl X' u with hρ
  set q := qC M u T C σ V with hqdef
  have hqg : QGood M u T C V (σ = true) q := qC_spec hq
  have hat : attach M u T C σ V X
      = V.image (fun v => v ∪ ρ) ∪ (X'.image (fun v => v.erase u)).image (fun y => q ∪ y) := by
    unfold attach
    simp only [← hX'def, ← hρ, ← hqdef]
  set Y := X'.image (fun v => v.erase u) with hY
  have herase : (insert u C).erase u = C := erase_insert huC
  have hYr : Realizes M C Y := by
    have := (hX'.erase huS).1
    rwa [herase] at this
  have htu := hX'.isTail_tl huS
  rw [← hρ] at htu
  have hρY : ρ ∈ Y := by
    rw [hY]
    exact mem_image.2 ⟨ρ, htu.1, erase_eq_of_notMem htu.2.1⟩
  have hρC : ρ ⊆ C := hYr.sub ρ hρY
  have hqT : q ⊆ T := hV.sub q hqg.1
  have nTC : ∀ r ∈ T, r ∉ C := fun r hr => disjoint_left.1 hTC hr
  have nCT : ∀ r ∈ C, r ∉ T := fun r hr => disjoint_right.1 hTC hr
  -- membership in the glued vertices
  have m1 : ∀ r ∈ T, ∀ v : Finset U, (r ∈ v ∪ ρ ↔ r ∈ v) := by
    intro r hr v
    rw [mem_union]
    exact ⟨fun h => h.resolve_right (fun c => nTC r hr (hρC c)), Or.inl⟩
  have m2 : ∀ r ∈ C, ∀ y : Finset U, (r ∈ q ∪ y ↔ r ∈ y) := by
    intro r hr y
    rw [mem_union]
    exact ⟨fun h => h.resolve_left (fun c => nCT r hr (hqT c)), Or.inr⟩
  have m3 : ∀ r ∈ C, ∀ v ∈ V, (r ∈ v ∪ ρ ↔ r ∈ ρ) := by
    intro r hr v hv
    rw [mem_union]
    exact ⟨fun h => h.resolve_left (fun c => nCT r hr (hV.sub v hv c)), Or.inr⟩
  have m4 : ∀ r ∈ T, ∀ y ∈ Y, (r ∈ q ∪ y ↔ r ∈ q) := by
    intro r hr y hy
    rw [mem_union]
    exact ⟨fun h => h.resolve_right (fun c => nTC r hr (hYr.sub y hy c)), Or.inl⟩
  have i1 : ∀ v ∈ V, v ∪ ρ ∈ attach M u T C σ V X := fun v hv => by
    rw [hat]; exact mem_union_left _ (mem_image_of_mem _ hv)
  have i2 : ∀ y ∈ Y, q ∪ y ∈ attach M u T C σ V X := fun y hy => by
    rw [hat]; exact mem_union_right _ (mem_image_of_mem _ hy)
  have edgeT : ∀ r ∈ T, ∀ t, IsTail V r t → IsTail (attach M u T C σ V X) r (t ∪ ρ) := by
    intro r hr t ht
    refine ⟨i1 t ht.1, fun c => ht.2.1 ((m1 r hr t).1 c), ?_⟩
    rw [← insert_union]
    exact i1 _ ht.2.2
  have edgeC : ∀ r ∈ C, ∃ t', IsTail (attach M u T C σ V X) r t' ∧ (u ∈ t' ↔ σ = true) := by
    intro r hr
    have hrS := hCS hr
    have hur : u ≠ r := fun e => huC (e ▸ hr)
    have ht := hX'.isTail_tl hrS
    refine ⟨q ∪ (tl X' r).erase u, ⟨i2 _ (mem_image_of_mem _ ht.1), ?_, ?_⟩, ?_⟩
    · rw [m2 r hr]
      exact fun c => ht.2.1 (mem_of_mem_erase c)
    · have : insert r (q ∪ (tl X' r).erase u) = q ∪ (insert r (tl X' r)).erase u := by
        rw [erase_insert_of_ne hur.symm, union_insert]
      rw [this]
      exact i2 _ (mem_image_of_mem _ ht.2.2)
    · rw [mem_union]
      simp only [mem_erase, ne_eq, not_true_eq_false, false_and, or_false]
      exact hqg.2.1
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, edgeC⟩
  · exact ⟨_, i1 q hqg.1⟩
  · -- size
    have hcommon : q ∪ ρ ∈ V.image (fun v => v ∪ ρ) ∩ Y.image (fun y => q ∪ y) :=
      mem_inter.2 ⟨mem_image_of_mem _ hqg.1, mem_image_of_mem _ hρY⟩
    have h1 := card_union_add_card_inter (V.image (fun v => v ∪ ρ)) (Y.image (fun y => q ∪ y))
    have h2 : 0 < (V.image (fun v => v ∪ ρ) ∩ Y.image (fun y => q ∪ y)).card :=
      card_pos.2 ⟨_, hcommon⟩
    have h3 : (V.image (fun v => v ∪ ρ)).card ≤ V.card := card_image_le
    have h4 : (Y.image (fun y => q ∪ y)).card ≤ Y.card := card_image_le
    have h5 := hV.card_le
    have h6 := hYr.card_le
    rw [hat, card_union_of_disjoint hTC]
    omega
  · intro v hv
    rw [hat, mem_union] at hv
    rcases hv with hv | hv
    · obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
      exact union_subset_union (hV.sub w hw) hρC
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hv
      exact union_subset_union hqT (hYr.sub y hy)
  · intro r hr
    rcases mem_union.1 hr with hr | hr
    · obtain ⟨t, ht⟩ := hV.edge r hr
      exact ⟨_, edgeT r hr t ht⟩
    · obtain ⟨t', ht', -⟩ := edgeC r hr
      exact ⟨t', ht'⟩
  · intro a
    by_cases c0 : ∀ r ∈ C, M r a = 0
    · obtain ⟨P, hP, Q, hQ, hrep⟩ := hV.col a
      refine ⟨_, i1 P hP, _, i1 Q hQ, fun r hr => ?_⟩
      rcases mem_union.1 hr with hr | hr
      · rw [hrep r hr]
        unfold ent
        simp only [m1 r hr]
      · rw [c0 r hr]
        unfold ent
        simp only [m3 r hr P hP, m3 r hr Q hQ, sub_self]
    push Not at c0
    obtain ⟨s, hs, hsa⟩ := c0
    by_cases c1 : M u a = 0
    · obtain ⟨P, hP, Q, hQ, hrep⟩ := hX'.col a
      have hP' : P.erase u ∈ Y := mem_image_of_mem _ hP
      have hQ' : Q.erase u ∈ Y := mem_image_of_mem _ hQ
      refine ⟨_, i2 _ hP', _, i2 _ hQ', fun r hr => ?_⟩
      rcases mem_union.1 hr with hr | hr
      · rw [hzero a c1 ⟨s, hs, hsa⟩ r hr]
        unfold ent
        simp only [m4 r hr _ hP', m4 r hr _ hQ', sub_self]
      · have hur : r ≠ u := fun e => huC (e ▸ hr)
        rw [hrep r (hCS hr)]
        unfold ent
        simp only [m2 r hr, mem_erase, ne_eq, hur, not_false_eq_true, true_and]
    have hit : Hits M u C a := ⟨c1, s, hs, hsa⟩
    obtain ⟨p, hp, hVrep, hpσ⟩ := hqg.2.2 a hit
    obtain ⟨E, hE, F, hF, hXrep, huE, huF⟩ := hX'.sides huS c1 (¬σ)
    have hEρ : E.erase u = ρ := by
      have hsub : E.erase u ⊆ C := hYr.sub _ (mem_image_of_mem _ hE)
      ext r
      by_cases hr : r ∈ C
      · have hur : u ≠ r := fun e => huC (e ▸ hr)
        have := hX'.quad huS (hCS hr) hur hE (fun e => by
          have := (huE.symm.trans e).trans (hX'side r hr)
          exact not_iff_self this)
        rw [mem_erase, ← hρ] at *
        simp only [ne_eq, hur.symm, not_false_eq_true, true_and]
        exact this
      · exact iff_of_false (fun c => hr (hsub c)) (fun c => hr (hρC c))
    have hpρ : p ∪ ρ ∈ attach M u T C σ V X := i1 p hp
    have hFY : F.erase u ∈ Y := mem_image_of_mem _ hF
    have hqF : q ∪ F.erase u ∈ attach M u T C σ V X := i2 _ hFY
    have hEY : E.erase u ∈ Y := mem_image_of_mem _ hE
    -- entries of the two candidate ends
    have vT : ∀ r ∈ T, ent (p ∪ ρ) (q ∪ F.erase u) r = ent p q r := by
      intro r hr
      unfold ent
      simp only [m1 r hr, m4 r hr _ hFY]
    have vC : ∀ r ∈ C, ent (p ∪ ρ) (q ∪ F.erase u) r = ent E F r := by
      intro r hr
      have hur : r ≠ u := fun e => huC (e ▸ hr)
      unfold ent
      have h1 : (r ∈ p ∪ ρ ↔ r ∈ E) := by
        rw [m3 r hr p hp, ← hEρ, mem_erase]
        exact and_iff_right hur
      have h2 : (r ∈ q ∪ F.erase u ↔ r ∈ F) := by
        rw [m2 r hr, mem_erase]
        exact and_iff_right hur
      simp only [h1, h2]
    have vT' : ∀ r ∈ T, ent (q ∪ F.erase u) (p ∪ ρ) r = ent q p r := by
      intro r hr
      have := vT r hr
      unfold ent at this ⊢
      omega
    have vC' : ∀ r ∈ C, ent (q ∪ F.erase u) (p ∪ ρ) r = ent F E r := by
      intro r hr
      have := vC r hr
      unfold ent at this ⊢
      omega
    have huF' : u ∈ F ↔ σ := huF.trans not_not
    have huq := hqg.2.1
    have neg : ∀ x y : Finset U, ent x y u = -ent y x u := fun x y => by unfold ent; omega
    have nz : ent p q u ≠ 0 := by
      intro c
      have := ent_eq_zero.1 c
      exact not_iff_self (hpσ.symm.trans (this.trans huq))
    have same : ent E F u = ent p q u := by
      unfold ent
      simp only [huE, huF', hpσ, huq]
    have huT' := huT
    rcases hVrep with hVr | hVr
    · -- `q` is the tail
      have hM : M u a = ent q p u := hVr u huT
      have hX2 : Rep M (insert u C) a F E := by
        rcases hXrep with c | c
        · exfalso
          have e := c u huS
          rw [same, hM, neg p q] at e
          omega
        · exact c
      refine ⟨_, hqF, _, hpρ, fun r hr => ?_⟩
      rcases mem_union.1 hr with hr | hr
      · rw [vT' r hr]; exact hVr r hr
      · rw [vC' r hr]; exact hX2 r (hCS hr)
    · have hM : M u a = ent p q u := hVr u huT
      have hX2 : Rep M (insert u C) a E F := by
        rcases hXrep with c | c
        · exact c
        · exfalso
          have e := c u huS
          rw [neg F E, same, hM] at e
          omega
      refine ⟨_, hpρ, _, hqF, fun r hr => ?_⟩
      rcases mem_union.1 hr with hr | hr
      · rw [vT r hr]; exact hVr r hr
      · rw [vC r hr]; exact hX2 r (hCS hr)
  · intro r hr t ht
    refine ⟨_, edgeT r hr t ht, ?_⟩
    rw [mem_union]
    exact ⟨fun h => h.resolve_right (fun c => huC (hρC c)), Or.inl⟩

/-! ### The star case -/

lemma mem_flip {c : Finset U} {r x : U} : x ∈ c ∆ {r} ↔ (if x = r then x ∉ c else x ∈ c) := by
  rw [mem_symmDiff, mem_singleton]
  by_cases h : x = r <;> simp [h]

lemma Realizes.entry (h : Realizes M S V) {r : U} (hr : r ∈ S) (a : A) :
    M r a = -1 ∨ M r a = 0 ∨ M r a = 1 := by
  obtain ⟨P, -, Q, -, hrep⟩ := h.col a
  rw [hrep r hr]
  unfold ent
  split_ifs <;> simp

lemma star_realizes (hR : Realizes M S V) {c : Finset U} (hc : StarCol M S c) :
    Realizes M S (star S c) := by
  have hcm : c ∈ star S c := mem_insert_self _ _
  have hfm : ∀ r ∈ S, c ∆ {r} ∈ star S c := fun r hr =>
    mem_insert_of_mem (mem_image_of_mem _ hr)
  refine ⟨⟨c, hcm⟩, ?_, ?_, ?_, ?_⟩
  · exact (card_insert_le _ _).trans (Nat.succ_le_succ card_image_le)
  · intro v hv x hx
    rcases mem_insert.1 hv with rfl | hv
    · exact hc.1 hx
    obtain ⟨r, hr, rfl⟩ := mem_image.1 hv
    rw [mem_flip] at hx
    split_ifs at hx with e
    · exact e ▸ hr
    · exact hc.1 hx
  · intro r hr
    by_cases h : r ∈ c
    · have e : c ∆ {r} = c.erase r := by
        ext x
        rw [mem_flip, mem_erase]
        by_cases hx : x = r
        · subst hx; simp [h]
        · simp [hx]
      refine ⟨c.erase r, e ▸ hfm r hr, notMem_erase _ _, ?_⟩
      rw [insert_erase h]
      exact hcm
    · have e : c ∆ {r} = insert r c := by
        ext x
        rw [mem_flip, mem_insert]
        by_cases hx : x = r
        · subst hx; simp [h]
        · simp [hx]
      exact ⟨c, hcm, h, e ▸ hfm r hr⟩
  · intro a
    by_cases c0 : ∀ r ∈ S, M r a = 0
    · exact ⟨c, hcm, c, hcm, fun r hr => by rw [c0 r hr]; simp [ent]⟩
    push Not at c0
    obtain ⟨r, hr, hra⟩ := c0
    have hv : M r a = -1 ∨ M r a = 1 := by
      rcases hR.entry hr a with h | h | h
      · exact Or.inl h
      · exact absurd h hra
      · exact Or.inr h
    by_cases c1 : ∀ s ∈ S, s ≠ r → M s a = 0
    · have other : ∀ x ∈ S, x ≠ r → ∀ P Q : Finset U, (P = c ∨ P = c ∆ {r}) →
          (Q = c ∨ Q = c ∆ {r}) → M x a = ent P Q x := by
        intro x hx hxr P Q hP hQ
        have : ∀ P : Finset U, (P = c ∨ P = c ∆ {r}) → (x ∈ P ↔ x ∈ c) := by
          rintro P (rfl | rfl)
          · rfl
          · rw [mem_flip, if_neg hxr]
        rw [c1 x hx hxr]
        exact (ent_eq_zero.2 ((this P hP).trans (this Q hQ).symm)).symm
      have pick : ∃ P Q : Finset U, (P = c ∨ P = c ∆ {r}) ∧ (Q = c ∨ Q = c ∆ {r}) ∧
          M r a = ent P Q r := by
        have f : (r ∈ c ∆ {r} ↔ r ∉ c) := by rw [mem_flip, if_pos rfl]
        by_cases hrc : r ∈ c <;> rcases hv with h | h
        · exact ⟨c, c ∆ {r}, Or.inl rfl, Or.inr rfl, by simp [ent, f, hrc, h]⟩
        · exact ⟨c ∆ {r}, c, Or.inr rfl, Or.inl rfl, by simp [ent, f, hrc, h]⟩
        · exact ⟨c ∆ {r}, c, Or.inr rfl, Or.inl rfl, by simp [ent, f, hrc, h]⟩
        · exact ⟨c, c ∆ {r}, Or.inl rfl, Or.inr rfl, by simp [ent, f, hrc, h]⟩
      obtain ⟨P, Q, hP, hQ, hPQ⟩ := pick
      have mem : ∀ P : Finset U, (P = c ∨ P = c ∆ {r}) → P ∈ star S c := by
        rintro P (rfl | rfl)
        · exact hcm
        · exact hfm r hr
      refine ⟨P, mem P hP, Q, mem Q hQ, fun x hx => ?_⟩
      by_cases hxr : x = r
      · rw [hxr]; exact hPQ
      · exact other x hx hxr P Q hP hQ
    push Not at c1
    obtain ⟨s, hs, hsr, hsa⟩ := c1
    have hw : M s a = -1 ∨ M s a = 1 := by
      rcases hR.entry hs a with h | h | h
      · exact Or.inl h
      · exact absurd h hsa
      · exact Or.inr h
    have rel := hc.2 a r hr s hs hsr.symm hra hsa
    have rest : ∀ x ∈ S, x ≠ r → x ≠ s → M x a = 0 := by
      intro x hx hxr hxs
      by_contra hxa
      have r1 := hc.2 a x hx r hr hxr hxa hra
      have r2 := hc.2 a x hx s hs hxs hxa hsa
      have hz : M x a = -1 ∨ M x a = 1 := by
        rcases hR.entry hx a with h | h | h
        · exact Or.inl h
        · exact absurd h hxa
        · exact Or.inr h
      rcases hv with h1 | h1 <;> rcases hw with h2 | h2 <;> rcases hz with h3 | h3 <;>
        rw [h1, h2] at rel <;> rw [h3, h1] at r1 <;> rw [h3, h2] at r2 <;>
        by_cases k1 : r ∈ c <;> by_cases k2 : s ∈ c <;> by_cases k3 : x ∈ c <;>
        simp [k1, k2, k3] at rel r1 r2
    have val : ∀ x ∈ S, M x a = ent (c ∆ {s}) (c ∆ {r}) x ∨ x = r ∨ x = s := by
      intro x hx
      by_cases hxr : x = r
      · exact Or.inr (Or.inl hxr)
      by_cases hxs : x = s
      · exact Or.inr (Or.inr hxs)
      refine Or.inl ?_
      rw [rest x hx hxr hxs]
      exact (ent_eq_zero.2 (by rw [mem_flip, mem_flip, if_neg hxs, if_neg hxr])).symm
    have er : ent (c ∆ {s}) (c ∆ {r}) r = if r ∈ c then -1 else 1 := by
      unfold ent
      simp only [mem_flip, if_true, if_neg hsr.symm]
      split_ifs <;> simp_all
    have es : ent (c ∆ {s}) (c ∆ {r}) s = if s ∈ c then 1 else -1 := by
      unfold ent
      simp only [mem_flip, if_true, if_neg hsr]
      split_ifs <;> simp_all
    have swap : ∀ x, ent (c ∆ {r}) (c ∆ {s}) x = -ent (c ∆ {s}) (c ∆ {r}) x := by
      intro x; unfold ent; omega
    by_cases o : M r a = if r ∈ c then -1 else 1
    · have os : M s a = if s ∈ c then 1 else -1 := by
        rcases hv with h1 | h1 <;> rcases hw with h2 | h2 <;>
          by_cases k1 : r ∈ c <;> by_cases k2 : s ∈ c <;> simp_all
      refine ⟨_, hfm s hs, _, hfm r hr, fun x hx => ?_⟩
      rcases val x hx with h | h | h
      · exact h
      · rw [h, er]; exact o
      · rw [h, es]; exact os
    · have or : M r a = -(if r ∈ c then -1 else 1) := by
        rcases hv with h1 | h1 <;> by_cases k1 : r ∈ c <;> simp_all
      have os : M s a = -(if s ∈ c then 1 else -1) := by
        rcases hv with h1 | h1 <;> rcases hw with h2 | h2 <;>
          by_cases k1 : r ∈ c <;> by_cases k2 : s ∈ c <;> simp_all
      refine ⟨_, hfm r hr, _, hfm s hs, fun x hx => ?_⟩
      rw [swap]
      rcases val x hx with h | h | h
      · rw [← h]
        by_cases hxr : x = r
        · rw [hxr] at h ⊢
          exact absurd (h.trans er) o
        by_cases hxs : x = s
        · rw [hxs] at h ⊢
          rw [es] at h
          rw [os] at h ⊢
          split_ifs at h ⊢ <;> omega
        rw [rest x hx hxr hxs, neg_zero]
      · rw [h, er]; exact or
      · rw [h, es]; exact os

/-- With no splitting row, a star colouring exists. -/
lemma Realizes.exists_starCol (h : Realizes M S V)
    (hns : ¬∃ u ∈ S, 2 ≤ (classes M S u).card) : ∃ c, StarCol M S c := by
  classical
  have one : ∀ u ∈ S, ∀ x ∈ S.erase u, ∀ y ∈ S.erase u, (u ∈ tl V x ↔ u ∈ tl V y) := by
    intro u hu x hx y hy
    have hcard : (classes M S u).card ≤ 1 := by
      by_contra c
      exact hns ⟨u, hu, by omega⟩
    have e : cls M S u x = cls M S u y :=
      card_le_one.1 hcard _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
    have hJ : cls M S u x ∈ classes M S u := mem_image_of_mem _ hx
    exact h.bit_const hu hJ hu (u_notMem_class hJ) (self_mem_cls hx) (e ▸ self_mem_cls hy)
  refine ⟨S.filter (fun r => (tl V r).card % 2 = 1), filter_subset _ _, ?_⟩
  intro a r hr s hs hrs hra hsa
  obtain ⟨P, hP, Q, hQ, hrep⟩ := h.col a
  have diff : ∀ x ∈ S, M x a ≠ 0 → ¬(x ∈ P ↔ x ∈ Q) := fun x hx hxa e =>
    hxa (by rw [hrep x hx]; exact ent_eq_zero.2 e)
  have rest : ∀ x ∈ S, x ≠ r → x ≠ s → M x a = 0 := by
    intro x hx hxr hxs
    by_contra hxa
    have b1 := one r hr s (mem_erase.2 ⟨hrs.symm, hs⟩) x (mem_erase.2 ⟨hxr, hx⟩)
    have b2 := one s hs r (mem_erase.2 ⟨hrs, hr⟩) x (mem_erase.2 ⟨hxs, hx⟩)
    have b3 := one x hx r (mem_erase.2 ⟨hxr.symm, hr⟩) s (mem_erase.2 ⟨hxs.symm, hs⟩)
    have d1 := diff r hr hra
    have d2 := diff s hs hsa
    have d3 := diff x hx hxa
    -- at each end, at most one of the three rows is on the wrong side
    have key : ∀ v ∈ V,
        (¬(r ∈ v ↔ r ∈ tl V s) → (s ∈ v ↔ s ∈ tl V r)) ∧
        (¬(r ∈ v ↔ r ∈ tl V s) → (x ∈ v ↔ x ∈ tl V r)) ∧
        (¬(s ∈ v ↔ s ∈ tl V r) → (x ∈ v ↔ x ∈ tl V s)) := by
      intro v hv
      refine ⟨fun n => h.quad hr hs hrs hv n, fun n => ?_, fun n => ?_⟩
      · exact h.quad hr hx hxr.symm hv (fun e => n (e.trans b1.symm))
      · exact h.quad hs hx hxs.symm hv (fun e => n (e.trans b2.symm))
    have kP := key P hP
    have kQ := key Q hQ
    -- the reference bit of `x` does not depend on which other row is used
    have b3' : (x ∈ tl V r ↔ x ∈ tl V s) := b3
    rw [← b3'] at kP kQ
    by_cases p1 : r ∈ P <;> by_cases p2 : s ∈ P <;> by_cases p3 : x ∈ P <;>
      by_cases q1 : r ∈ Q <;> by_cases q2 : s ∈ Q <;> by_cases q3 : x ∈ Q <;>
      simp [p1, p2, p3, q1, q2, q3] at d1 d2 d3 kP kQ <;>
      by_cases g1 : r ∈ tl V s <;> by_cases g2 : s ∈ tl V r <;> by_cases g3 : x ∈ tl V r <;>
      simp [g1, g2, g3] at kP kQ
  -- the two tails agree outside `r` and `s`
  have htr := h.isTail_tl hr
  have hts := h.isTail_tl hs
  set K := ((tl V r).erase s) with hK
  have hKs : (tl V s).erase r = K := by
    ext x
    rw [hK, mem_erase, mem_erase]
    by_cases hxr : x = r
    · subst hxr
      simp [htr.2.1]
    by_cases hxs : x = s
    · subst hxs
      simp [hts.2.1]
    simp only [ne_eq, hxr, not_false_eq_true, true_and, hxs]
    by_cases hx : x ∈ S
    · have x0 := rest x hx hxr hxs
      have z1 := h.zcol hx hr hP hQ hrep x0 hra
      have z2 := h.zcol hx hs hP hQ hrep x0 hsa
      exact z2.1.symm.trans z1.1
    · exact iff_of_false (fun c => hx (h.sub _ hts.1 c)) (fun c => hx (h.sub _ htr.1 c))
  have c1 : (tl V r).card = K.card + (if s ∈ tl V r then 1 else 0) := by
    split_ifs with hm
    · rw [hK, card_erase_add_one hm]
    · rw [hK, erase_eq_of_notMem hm, Nat.add_zero]
  have c2 : (tl V s).card = K.card + (if r ∈ tl V s then 1 else 0) := by
    rw [← hKs]
    split_ifs with hm
    · rw [card_erase_add_one hm]
    · rw [erase_eq_of_notMem hm, Nat.add_zero]
  simp only [mem_filter, hr, hs, true_and]
  have q1 := fun v (hv : v ∈ V) => h.quad hr hs hrs hv
  have qP := q1 P hP
  have qQ := q1 Q hQ
  have d1 := diff r hr hra
  have d2 := diff s hs hsa
  rw [c1, c2, hrep r hr, hrep s hs]
  unfold ent
  by_cases g1 : r ∈ tl V s <;> by_cases g2 : s ∈ tl V r <;>
    by_cases p1 : r ∈ P <;> by_cases p2 : s ∈ P <;>
    by_cases q1 : r ∈ Q <;> by_cases q2 : s ∈ Q <;>
    simp [g1, g2, p1, p2, q1, q2] at d1 d2 qP qQ ⊢ <;> omega


lemma mem_classesL {C : Finset U} : C ∈ classesL M S u ↔ C ∈ classes M S u := by
  simp [classesL, classes, List.mem_dedup, List.mem_map, Finset.mem_sort]

lemma firstU_some {u : U} (h : firstU M S = some u) : u ∈ S ∧ 2 ≤ (classes M S u).card := by
  have := List.find?_some h
  have hm := List.mem_of_find?_eq_some h
  exact ⟨by simpa using hm, by simpa using this⟩

lemma firstU_none (h : firstU M S = none) : ¬∃ u ∈ S, 2 ≤ (classes M S u).card := by
  rintro ⟨u, hu, h2⟩
  have := List.find?_eq_none.1 h u (by simpa using hu)
  simp at this
  omega

lemma Realizes.goodCol_sigC (h : Realizes M S V) (hu : u ∈ S) :
    GoodCol M S u (fun J => sigC M S u J = true) := by
  classical
  obtain ⟨σ, hσ⟩ := h.exists_goodCol hu
  have key := twoCol_spec (classesL M S u)
    (fun I J => I ≠ J ∧ ¬ (Hangs M u J I ∨ Hangs M u I J)) (fun _ _ => False)
    (fun x y h => ⟨h.1.symm, fun hh => h.2 hh.symm⟩) (fun _ _ h => h.elim)
    (fun J => decide (σ J))
    (fun x hx y hy hxy hf => by
      have hxy' := hσ x (mem_classesL.1 hx) y (mem_classesL.1 hy) hxy.1
        (by simpa using hf)
      exact hxy.2 hxy')
    (fun _ _ _ _ h => h.elim)
  intro I hI J hJ hIJ hs
  by_contra hn
  exact key.1 I (mem_classesL.2 hI) J (mem_classesL.2 hJ) ⟨hIJ, hn⟩ (Bool.eq_iff_iff.2 hs)

lemma Realizes.starCol_starC (h : Realizes M S V)
    (hns : ¬∃ u ∈ S, 2 ≤ (classes M S u).card) : StarCol M S (starC M S) := by
  classical
  obtain ⟨c, hc⟩ := h.exists_starCol hns
  have key := twoCol_spec (S.sort (· ≤ ·))
    (fun r s => r ≠ s ∧ ∃ a, M r a ≠ 0 ∧ M s a ≠ 0 ∧ M r a = M s a)
    (fun r s => r ≠ s ∧ ∃ a, M r a ≠ 0 ∧ M s a ≠ 0 ∧ M r a ≠ M s a)
    (fun x y ⟨h1, a, h2, h3, h4⟩ => ⟨h1.symm, a, h3, h2, h4.symm⟩)
    (fun x y ⟨h1, a, h2, h3, h4⟩ => ⟨h1.symm, a, h3, h2, fun e => h4 e.symm⟩)
    (fun r => decide (r ∈ c))
    (fun x hx y hy ⟨hne, a, h2, h3, h4⟩ hf => by
      have := (hc.2 a x (by simpa using hx) y (by simpa using hy) hne h2 h3).1 h4
      simp at hf
      exact this hf)
    (fun x hx y hy ⟨hne, a, h2, h3, h4⟩ => by
      have : ¬ ¬ (x ∈ c ↔ y ∈ c) := fun hh =>
        h4 ((hc.2 a x (by simpa using hx) y (by simpa using hy) hne h2 h3).2 hh)
      simpa using not_not.1 this)
  refine ⟨filter_subset _ _, fun a r hr s hs hrs h1 h2 => ?_⟩
  have hrl : r ∈ S.sort (· ≤ ·) := by simpa using hr
  have hsl : s ∈ S.sort (· ≤ ·) := by simpa using hs
  simp only [starC, mem_filter, hr, hs, true_and]
  constructor
  · intro e
    have := key.1 r hrl s hsl ⟨hrs, a, h1, h2, e⟩
    intro hh
    exact this (Bool.eq_iff_iff.2 hh)
  · intro hh
    by_contra e
    exact hh (Bool.eq_iff_iff.1 (key.2 r hrl s hsl ⟨hrs, a, h1, h2, e⟩))

/-! ### The procedure -/

lemma glueAll_spec (hR : Realizes M S V) (hu : u ∈ S) {σ : Finset U → Bool}
    (hσ : GoodCol M S u (fun D => σ D = true)) (X : Finset U → Finset (Finset U))
    (hX : ∀ C ∈ classes M S u, Realizes M (insert u C) (X C)) :
    ∀ L : List (Finset U), (∀ C ∈ L, C ∈ classes M S u) → L.Nodup →
      L.Pairwise (fun I J => key M u I ≤ key M u J) →
      Realizes M (glueAll M u σ X L).1 (glueAll M u σ X L).2 ∧
      (∀ r, r ∈ (glueAll M u σ X L).1 ↔ r = u ∨ ∃ C ∈ L, r ∈ C) ∧
      (∀ D ∈ L, ∀ r ∈ D, ∀ t, IsTail (glueAll M u σ X L).2 r t → (u ∈ t ↔ σ D = true)) := by
  classical
  intro L
  induction L with
  | nil =>
    intro _ _ _
    refine ⟨?_, by simp [glueAll], by simp⟩
    simp only [glueAll]
    refine ⟨⟨∅, by simp⟩, ?_, ?_, ?_, ?_⟩
    · exact (card_insert_le _ _).trans (by simp)
    · intro v hv
      rcases mem_insert.1 hv with rfl | hv
      · exact empty_subset _
      · rw [mem_singleton.1 hv]
    · intro r hr
      rw [mem_singleton.1 hr]
      exact ⟨∅, by simp [IsTail]⟩
    · intro a
      have h0 : (∅ : Finset U) ∈ ({∅, {u}} : Finset (Finset U)) := by simp
      have h1 : ({u} : Finset U) ∈ ({∅, {u}} : Finset (Finset U)) := by simp
      rcases hR.entry hu a with h | h | h
      · refine ⟨_, h1, _, h0, fun r hr => ?_⟩
        rw [mem_singleton.1 hr, h]; simp [ent]
      · refine ⟨_, h0, _, h0, fun r hr => ?_⟩
        rw [mem_singleton.1 hr, h]; simp [ent]
      · refine ⟨_, h0, _, h1, fun r hr => ?_⟩
        rw [mem_singleton.1 hr, h]; simp [ent]
  | cons C L ih =>
    intro hmem hnd hsort
    have hC := hmem C List.mem_cons_self
    have hL : ∀ D ∈ L, D ∈ classes M S u := fun D hD => hmem D (List.mem_cons_of_mem _ hD)
    obtain ⟨hCL, hnd'⟩ := List.nodup_cons.1 hnd
    obtain ⟨hkey, hsort'⟩ := List.pairwise_cons.1 hsort
    obtain ⟨hV, hrows, hsides⟩ := ih hL hnd' hsort'
    have e1 : (glueAll M u σ X (C :: L)).1 = (glueAll M u σ X L).1 ∪ C := rfl
    have e2 : (glueAll M u σ X (C :: L)).2
        = attach M u (glueAll M u σ X L).1 C (σ C) (glueAll M u σ X L).2 (X C) := rfl
    set T := (glueAll M u σ X L).1 with hT
    set W := (glueAll M u σ X L).2 with hW
    have huT : u ∈ T := (hrows u).2 (Or.inl rfl)
    have huC : u ∉ C := u_notMem_class hC
    have hTS : T ⊆ S := by
      intro r hr
      rcases (hrows r).1 hr with rfl | ⟨D, hD, hrD⟩
      · exact hu
      · exact class_sub (hL D hD) hrD
    have hdisj : Disjoint T C := by
      rw [disjoint_left]
      intro r hr hrC
      rcases (hrows r).1 hr with rfl | ⟨D, hD, hrD⟩
      · exact huC hrC
      · exact hCL (class_disjoint (hL D hD) hC hrD hrC ▸ hD)
    have hXC := hX C hC
    have hCS : C ⊆ insert u C := subset_insert _ _
    have huS' : u ∈ insert u C := mem_insert_self _ _
    -- the rows of `C` are on one side of `u` in `X C`
    have hbit : ∀ r ∈ C, ∀ s ∈ C, (u ∈ tl (X C) r ↔ u ∈ tl (X C) s) := by
      intro r hr s hs
      refine class_const hC (fun x => u ∈ tl (X C) x) ?_ hr hs
      rintro x hx y hy ⟨-, -, a, h0, hxa, hya⟩
      obtain ⟨P, hP, Q, hQ, hrep⟩ := hXC.col a
      have z1 := hXC.zcol huS' (hCS hx) hP hQ hrep h0 hxa
      have z2 := hXC.zcol huS' (hCS hy) hP hQ hrep h0 hya
      exact z1.1.symm.trans z2.1
    have hzero : ∀ a, M u a = 0 → (∃ s ∈ C, M s a ≠ 0) → ∀ r ∈ T, M r a = 0 := by
      intro a h0 ⟨s, hs, hsa⟩ r hr
      rcases (hrows r).1 hr with rfl | ⟨D, hD, hrD⟩
      · exact h0
      by_contra hra
      have hrS := (of_mem_classes (hL D hD)).2 hrD
      have := class_closed hC h0 hs hsa hrS hra
      exact hCL (class_disjoint (hL D hD) hC hrD this ▸ hD)
    have huedge := hV.isTail_tl huT
    have hq : ∃ q, QGood M u T C W (σ C = true) q := by
      by_cases hit : ∃ a, Hits M u C a
      swap
      · have : ∃ q ∈ W, (u ∈ q ↔ σ C = true) := by
          by_cases s : σ C
          · exact ⟨_, huedge.2.2, iff_of_true (mem_insert_self _ _) s⟩
          · exact ⟨_, huedge.1, iff_of_false huedge.2.1 s⟩
        obtain ⟨q, hq1, hq2⟩ := this
        exact ⟨q, hq1, hq2, fun a ha => absurd ⟨a, ha⟩ hit⟩
      obtain ⟨a0, ha0⟩ := hit
      obtain ⟨q, hqW, p0, hp0, hrep0, huq, hup0⟩ := hV.sides huT ha0.1 (σ C = true)
      refine ⟨q, hqW, huq, fun a ha => ?_⟩
      obtain ⟨q', hq'W, p, hp, hrep, huq', hup⟩ := hV.sides huT ha.1 (σ C = true)
      have : q = q' := by
        ext r
        by_cases hr : r ∈ T
        swap
        · exact iff_of_false (fun c => hr (hV.sub q hqW c)) (fun c => hr (hV.sub q' hq'W c))
        rcases (hrows r).1 hr with rfl | ⟨D, hD, hrD⟩
        · exact huq.trans huq'.symm
        have hur : u ≠ r := fun e => u_notMem_class (hL D hD) (e ▸ hrD)
        have hD' := hsides D hD r hrD _ (hV.isTail_tl hr)
        have far : ∀ v ∈ W, (u ∈ v ↔ ¬ u ∈ tl W r) → (r ∈ v ↔ r ∈ tl W u) := by
          intro v hv e
          exact hV.quad huT hr hur hv (fun c => iff_not_self (c.symm.trans e))
        by_cases hσD : (σ D = true ↔ σ C = true)
        swap
        · have e : (σ C = true ↔ ¬ u ∈ tl W r) := by
            rw [hD']
            by_cases x : σ C <;> by_cases y : σ D <;> simp_all
          rw [far q hqW (huq.trans e), far q' hq'W (huq'.trans e)]
        have hDC : C ≠ D := fun e => hCL (e ▸ hD)
        have hang : Hangs M u C D :=
          hangs_of_key (hσ D (hL D hD) C hC hDC.symm hσD) (hkey D hD)
        have e : (¬σ C = true ↔ ¬ u ∈ tl W r) := not_congr (hσD.symm.trans hD'.symm)
        have f1 := far p0 hp0 (hup0.trans e)
        have f2 := far p hp (hup.trans e)
        have pr := hang a0 a ha0 ha r hrD
        rw [(prod_eq (σ := (σ C = true)) hrep0 huT hr huq hup0).2,
          (prod_eq (σ := (σ C = true)) hrep huT hr huq' hup).2] at pr
        have pr' : ent p0 q r = ent p q' r := by
          by_cases s : σ C <;> simp [s] at pr <;> exact pr
        unfold ent at pr'
        simp only [f1, f2] at pr'
        by_cases x : r ∈ q <;> by_cases y : r ∈ q' <;> simp [x, y] at pr' ⊢ <;> split_ifs at pr' <;> omega
      exact ⟨p, hp, this ▸ hrep, hup⟩
    obtain ⟨hreal, hedgeT, hedgeC⟩ :=
      attach_spec M u T C (σ C) W (X C) hV hXC huT huC hdisj hbit hzero hq
    rw [e1, e2]
    refine ⟨hreal, ?_, ?_⟩
    · intro r
      rw [mem_union, hrows]
      simp only [List.mem_cons, exists_eq_or_imp]
      rw [or_assoc, or_comm (a := ∃ C ∈ L, r ∈ C)]
    · intro D hD r hr t ht
      rcases List.mem_cons.1 hD with rfl | hD
      · obtain ⟨t', ht', h'⟩ := hedgeC r hr
        rw [hreal.tail_unique (mem_union_right _ hr) ht ht']
        exact h'
      · have hrT : r ∈ T := (hrows r).2 (Or.inr ⟨D, hD, hr⟩)
        obtain ⟨t0, ht0⟩ := hV.edge r hrT
        obtain ⟨t', ht', h'⟩ := hedgeT r hrT t0 ht0
        rw [hreal.tail_unique (mem_union_left _ hrT) ht ht']
        exact h'.trans (hsides D hD r hr t0 ht0)

lemma card_insert_class_lt (hu : u ∈ S) (h2 : 2 ≤ (classes M S u).card) {C : Finset U}
    (hC : C ∈ classes M S u) : (insert u C).card < S.card := by
  obtain ⟨D, hD, hDC⟩ := exists_mem_ne (by omega : 1 < (classes M S u).card) C
  obtain ⟨r, hr⟩ := class_nonempty hD
  refine card_lt_card ⟨insert_subset hu (class_sub hC), fun h => ?_⟩
  rcases mem_insert.1 (h (class_sub hD hr)) with e | e
  · exact u_notMem_class hD (e ▸ hr)
  · exact hDC (class_disjoint hD hC hr e)

/-- The procedure `realizeAux` is correct whenever some realization exists. -/
theorem realizeAux_spec (M : U → A → ℤ) (S : Finset U) (h : ∃ V, Realizes M S V) :
    Realizes M S (realizeAux M S) := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    obtain ⟨V, hV⟩ := h
    rw [realizeAux]
    split_ifs with h0 hs
    · subst h0
      refine ⟨⟨∅, by simp⟩, by simp, by simp, by simp, fun a => ⟨∅, by simp, ∅, by simp, ?_⟩⟩
      simp [Rep]
    · rcases hfu : firstU M S with _ | u
      swap
      obtain ⟨hu, h2⟩ := firstU_some hfu
      set σ := sigC M S u with hσdef
      have hσ : GoodCol M S u (fun D => σ D = true) := hV.goodCol_sigC hu
      set X := fun C : Finset U =>
        if _hC : (insert u C).card < S.card then realizeAux M (insert u C) else ∅ with hXdef
      have hX : ∀ C ∈ classes M S u, Realizes M (insert u C) (X C) := by
        intro C hC
        have hlt := card_insert_class_lt hu h2 hC
        have hsub : insert u C ⊆ S := insert_subset hu (class_sub hC)
        simp only [hXdef, dif_pos hlt]
        exact ih _ (hn ▸ hlt) _ ⟨_, hV.contract hsub⟩ rfl
      have perm : (order M S u).Perm (classesL M S u) := List.perm_insertionSort _ _
      have hmem : ∀ C, C ∈ order M S u ↔ C ∈ classes M S u := fun C =>
        perm.mem_iff.trans mem_classesL
      have hnd : (order M S u).Nodup := perm.nodup_iff.2 (List.nodup_dedup _)
      have hsort : (order M S u).Pairwise (fun I J => key M u I ≤ key M u J) := by
        have : Std.Total (fun I J : Finset U => key M u I ≤ key M u J) :=
          ⟨fun a b => le_total _ _⟩
        have : IsTrans (Finset U) (fun I J => key M u I ≤ key M u J) :=
          ⟨fun a b c => le_trans⟩
        exact List.pairwise_insertionSort _ _
      obtain ⟨hreal, hrows, -⟩ :=
        glueAll_spec hV hu hσ X hX (order M S u) (fun C hC => (hmem C).1 hC) hnd hsort
      have : (glueAll M u σ X (order M S u)).1 = S := by
        ext r
        rw [hrows]
        constructor
        · rintro (rfl | ⟨C, hC, hrC⟩)
          · exact hu
          · exact class_sub ((hmem C).1 hC) hrC
        · intro hr
          by_cases e : r = u
          · exact Or.inl e
          · have hr' : r ∈ S.erase u := mem_erase.2 ⟨e, hr⟩
            exact Or.inr ⟨cls M S u r, (hmem _).2 (mem_image_of_mem _ hr'), self_mem_cls hr'⟩
      rw [this] at hreal
      exact hreal
      · exact star_realizes hV (hV.starCol_starC (firstU_none hfu))

/-! ### Trees -/

section Tree

variable {W : Type*} [DecidableEq W]

/-- How often the walk `w` uses the arc `(x, y)` forwards, minus how often backwards. -/
def arcSign {G : SimpleGraph W} (x y : W) {v z : W} (w : G.Walk v z) : ℤ :=
  (w.darts.map (fun d => (if d.fst = x ∧ d.snd = y then (1 : ℤ) else 0)
    - (if d.fst = y ∧ d.snd = x then 1 else 0))).sum

/-- A walk crosses the arc `(x, y)` according to the sides of its ends. -/
lemma arcSign_eq {G : SimpleGraph W} {x y : W} (side : W → Prop) [DecidablePred side]
    (hx : ¬side x) (hy : side y)
    (other : ∀ v z, G.Adj v z → s(v, z) ≠ s(x, y) → (side v ↔ side z))
    {v z : W} (w : G.Walk v z) :
    arcSign x y w = (if side z then 1 else 0) - (if side v then 1 else 0) := by
  induction w with
  | nil => simp [arcSign]
  | @cons a b c hab p ih =>
    have e : arcSign x y (SimpleGraph.Walk.cons hab p)
        = ((if a = x ∧ b = y then (1 : ℤ) else 0) - (if a = y ∧ b = x then 1 else 0))
          + arcSign x y p := by
      simp [arcSign]
    rw [e, ih]
    have hxy : x ≠ y := fun h => hx (h ▸ hy)
    by_cases h1 : a = x ∧ b = y
    · obtain ⟨rfl, rfl⟩ := h1
      simp [hxy, hx, hy]
      try (split_ifs <;> omega)
    by_cases h2 : a = y ∧ b = x
    · obtain ⟨rfl, rfl⟩ := h2
      simp [hxy.symm, hx, hy]
      try (split_ifs <;> omega)
    have : (side a ↔ side b) := by
      refine other a b hab (fun e => ?_)
      rcases Sym2.eq_iff.1 e with h | h
      · exact h1 h
      · exact h2 h
    simp only [h1, h2, if_false, sub_self, zero_add, this]

variable [Fintype U]

def arcGraph (tail head : U → W) : SimpleGraph W :=
  SimpleGraph.fromEdgeSet (Set.range (fun r => s(tail r, head r)))

/-- A realization of a matrix by a tree with arcs. -/
structure IsTreeRealization (M : U → A → ℤ) (tail head : U → W) (p q : A → W) : Prop where
  isTree : (arcGraph tail head).IsTree
  ne : ∀ r, tail r ≠ head r
  inj : Function.Injective (fun r => s(tail r, head r))
  sign : ∀ a, ∀ w : (arcGraph tail head).Walk (p a) (q a), w.IsPath → ∀ r,
    M r a = arcSign (tail r) (head r) w

/-- From a tree to row sets. -/
lemma realizes_of_tree [Fintype W] (hW : Fintype.card W = Fintype.card U + 1)
    {M : U → A → ℤ} {tail head : U → W} {p q : A → W}
    (h : IsTreeRealization M tail head p q) : ∃ V, Realizes M Finset.univ V := by
  classical
  set G := arcGraph tail head with hG
  have adj : ∀ r, G.Adj (tail r) (head r) := by
    intro r
    rw [hG, arcGraph, SimpleGraph.fromEdgeSet_adj]
    exact ⟨⟨r, rfl⟩, h.ne r⟩
  let H : U → SimpleGraph W := fun r => G.deleteEdges {s(tail r, head r)}
  let side : U → W → Prop := fun r v => (H r).Reachable v (head r)
  have hbridge : ∀ r, ¬side r (tail r) := by
    intro r
    have := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 h.isTree.isAcyclic (adj r)
    exact SimpleGraph.isBridge_iff.1 this
  have hhead : ∀ r, side r (head r) := fun r => SimpleGraph.Reachable.refl _
  have hother : ∀ r v z, G.Adj v z → s(v, z) ≠ s(tail r, head r) → (side r v ↔ side r z) := by
    intro r v z hvz hne
    have a1 : (H r).Adj v z := by
      simp only [H, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      exact ⟨hvz, hne⟩
    exact ⟨fun k => a1.reachable.symm.trans k, fun k => a1.reachable.trans k⟩
  let vset : W → Finset U := fun v => Finset.univ.filter (fun r => side r v)
  have mem : ∀ v r, r ∈ vset v ↔ side r v := fun v r => by simp [vset]
  have hed : ∀ r, vset (head r) = insert r (vset (tail r)) := by
    intro r
    ext s
    rw [mem_insert, mem, mem]
    by_cases e : s = r
    · subst e
      exact iff_of_true (hhead s) (Or.inl rfl)
    have : (side s (tail r) ↔ side s (head r)) :=
      hother s _ _ (adj r) (fun c => e (h.inj c).symm)
    simp [e, this]
  refine ⟨Finset.univ.image vset, ?_, ?_, fun _ _ => subset_univ _, ?_, ?_⟩
  · have : Nonempty W := Fintype.card_pos_iff.1 (by omega)
    exact univ_nonempty.image _
  · exact card_image_le.trans (by simp [hW])
  · intro r _
    refine ⟨vset (tail r), mem_image_of_mem _ (mem_univ _), ?_, ?_⟩
    · rw [mem]; exact hbridge r
    · rw [← hed r]; exact mem_image_of_mem _ (mem_univ _)
  · intro a
    refine ⟨vset (p a), mem_image_of_mem _ (mem_univ _), vset (q a),
      mem_image_of_mem _ (mem_univ _), fun r _ => ?_⟩
    obtain ⟨w, hw⟩ := (h.isTree.connected.preconnected (p a) (q a)).exists_isPath
    rw [h.sign a w hw r, arcSign_eq (side r) (hbridge r) (hhead r) (hother r) w]
    simp only [ent, mem]

/-- In a tree, `pathSign` is the signed number of traversals by any path. -/
lemma pathSign_eq {W : Type} [DecidableEq W] {G : SimpleGraph W} (hG : G.IsTree) (x y v z : W)
    (w : G.Walk v z) (hw : w.IsPath) : pathSign G (x, y) v z = arcSign x y w := by
  classical
  have uniq : ∀ e : W × W, (∃ p : G.Walk v z, p.IsPath ∧ e ∈ p.darts.map (·.toProd)) ↔
      e ∈ w.darts.map (·.toProd) := by
    intro e
    constructor
    · rintro ⟨p, hp, he⟩
      rwa [(hG.existsUnique_path v z).unique hp hw] at he
    · exact fun he => ⟨w, hw, he⟩
  have hed : (w.darts.map SimpleGraph.Dart.edge).Nodup := hw.isTrail.edges_nodup
  have hnd : (w.darts.map (·.toProd)).Nodup :=
    (List.Nodup.of_map _ hed).map SimpleGraph.Dart.toProd_injective
  have count : ∀ e : W × W, ∀ l : List (W × W), l.Nodup →
      (l.map (fun d => if d = e then (1 : ℤ) else 0)).sum = if e ∈ l then 1 else 0 := by
    intro e l hl
    induction l with
    | nil => simp
    | cons c l ih =>
      obtain ⟨hc, hl'⟩ := List.nodup_cons.1 hl
      rw [List.map_cons, List.sum_cons, ih hl']
      by_cases h : c = e
      · subst h
        simp [hc]
      · simp [h, Ne.symm h]
  have split : ∀ l : List G.Dart,
      (l.map (fun d => (if d.fst = x ∧ d.snd = y then (1 : ℤ) else 0)
        - (if d.fst = y ∧ d.snd = x then 1 else 0))).sum
      = ((l.map (·.toProd)).map (fun d => if d = (x, y) then (1 : ℤ) else 0)).sum
        - ((l.map (·.toProd)).map (fun d => if d = (y, x) then (1 : ℤ) else 0)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons d l ih =>
      simp only [List.map_cons, List.sum_cons, ih, Prod.ext_iff]
      ring
  have excl : (x, y) ∈ w.darts.map (·.toProd) → (y, x) ∉ w.darts.map (·.toProd) := by
    intro h1 h2
    obtain ⟨d1, m1, e1⟩ := List.mem_map.1 h1
    obtain ⟨d2, m2, e2⟩ := List.mem_map.1 h2
    have : d1.edge = d2.edge := by
      simp only [SimpleGraph.Dart.edge, e1, e2]
      exact Sym2.eq_swap
    have := List.inj_on_of_nodup_map hed m1 m2 this
    rw [this, e2] at e1
    have hxy : y = x := congrArg Prod.fst e1
    have := d2.adj.ne
    rw [e2] at this
    exact this hxy
  unfold arcSign pathSign
  rw [split, count _ _ hnd, count _ _ hnd]
  simp only [uniq]
  by_cases h1 : (x, y) ∈ w.darts.map (·.toProd)
  · rw [if_pos h1, if_pos h1, if_neg (excl h1), sub_zero]
  · rw [if_neg h1, if_neg h1, zero_sub]
    split_ifs <;> simp

lemma label_spec {k n : ℕ} {M : Fin k → Fin n → ℤ} {V : Finset (Finset (Fin k))}
    (hV : Realizes M Finset.univ V) :
    IsTreeRealization M (fun r => ((label M V).1 r).1) (fun r => ((label M V).1 r).2)
      (fun a => ((label M V).2 a).1) (fun a => ((label M V).2 a).2) := by
  classical
  have hcard : V.card = k + 1 := by
    have h1 := hV.lt_card
    have h2 := hV.card_le
    rw [card_univ, Fintype.card_fin] at h1 h2
    omega
  set L := fl V with hL
  have hnd : L.Nodup := Finset.sort_nodup _ _
  have hmemL : ∀ v, v ∈ L ↔ v ∈ V := fun v => Finset.mem_sort _
  have hlen : L.length = k + 1 := by rw [hL, fl, Finset.length_sort, hcard]
  set f : Fin (k + 1) → Finset (Fin k) := fun i => L.getD i.1 ∅ with hf
  have fget : ∀ i : Fin (k + 1), f i = L[i.1]'(by omega) := by
    intro i
    simp [hf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i.1 < L.length by
      omega)]
  have finj : Function.Injective f := by
    intro i j e
    rw [fget, fget] at e
    exact Fin.ext (hnd.getElem_inj_iff.1 e)
  have fsur : ∀ v ∈ V, ∃ i, f i = v := by
    intro v hv
    obtain ⟨n, hn, e⟩ := List.mem_iff_getElem.1 ((hmemL v).2 hv)
    exact ⟨⟨n, by omega⟩, by rw [fget]; exact e⟩
  have fmem : ∀ i, f i ∈ V := fun i => by
    rw [fget]; exact (hmemL _).1 (List.getElem_mem _)
  set num : Finset (Fin k) → Fin (k + 1) := fun x =>
    ⟨min (L.idxOf x) k, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ with hnum
  have fnum : ∀ v ∈ V, f (num v) = v := by
    intro v hv
    have h1 : L.idxOf v < L.length := List.idxOf_lt_length_iff.2 ((hmemL v).2 hv)
    have h2 : min (L.idxOf v) k = L.idxOf v := min_eq_left (by omega)
    rw [fget]
    simp only [hnum, h2]
    exact List.getElem_idxOf h1
  set ends : (Fin n) → Finset (Fin k) × Finset (Fin k) := fun a =>
    ((L.flatMap fun P => L.map fun Q => (P, Q)).find?
      (fun e => decide (Rep M Finset.univ a e.1 e.2))).getD (∅, ∅) with hends
  have hE : ∀ a, (ends a).1 ∈ V ∧ (ends a).2 ∈ V ∧ Rep M Finset.univ a (ends a).1 (ends a).2 := by
    intro a
    obtain ⟨P, hP, Q, hQ, hr⟩ := hV.col a
    have hs : ((L.flatMap fun P => L.map fun Q => (P, Q)).find?
        (fun e => decide (Rep M Finset.univ a e.1 e.2))).isSome := by
      rw [List.find?_isSome]
      exact ⟨(P, Q), by simp [List.mem_flatMap, hmemL, hP, hQ], by simpa using hr⟩
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hs
    have h1 := List.find?_some he
    have h2 := List.mem_of_find?_eq_some he
    simp only [List.mem_flatMap, List.mem_map] at h2
    obtain ⟨P', hP', Q', hQ', rfl⟩ := h2
    simp only [hends, he, Option.getD_some]
    exact ⟨(hmemL _).1 hP', (hmemL _).1 hQ', by simpa using h1⟩
  have et : (fun r => ((label M V).1 r).1) = fun r => num (tl V r) := rfl
  have eh : (fun r => ((label M V).1 r).2) = fun r => num (insert r (tl V r)) := rfl
  have ep : (fun a => ((label M V).2 a).1) = fun a => num (ends a).1 := rfl
  have eq : (fun a => ((label M V).2 a).2) = fun a => num (ends a).2 := rfl
  rw [et, eh, ep, eq]
  set tail : (Fin k) → Fin (k + 1) := fun r => num (tl V r) with htail
  set head : (Fin k) → Fin (k + 1) := fun r => num (insert r (tl V r)) with hhead
  have ht : ∀ r, f (tail r) = tl V r := fun r => fnum _ (hV.isTail_tl (mem_univ r)).1
  have hh : ∀ r, f (head r) = insert r (tl V r) := fun r =>
    fnum _ (hV.isTail_tl (mem_univ r)).2.2
  have hnot : ∀ r, r ∉ tl V r := fun r => (hV.isTail_tl (mem_univ r)).2.1
  have hne : ∀ r, tail r ≠ head r := by
    intro r e
    have := congrArg f e
    rw [ht, hh] at this
    exact hnot r (this ▸ mem_insert_self _ _)
  -- the bit `s` does not change along the arc `r ≠ s`
  have keep : ∀ r s, s ≠ r → (s ∈ f (tail r) ↔ s ∈ f (head r)) := by
    intro r s e
    rw [ht, hh, mem_insert]
    simp [e]
  have hinj : Function.Injective (fun r => s(tail r, head r)) := by
    intro r s e
    by_contra hrs
    rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have k := keep s r hrs
      rw [← h1, ← h2, ht, hh] at k
      exact hnot r (k.2 (mem_insert_self _ _))
    · have k := keep s r hrs
      rw [← h1, ← h2, ht, hh] at k
      exact hnot r (k.1 (mem_insert_self _ _))
  have adj : ∀ r, (arcGraph tail head).Adj (tail r) (head r) := by
    intro r
    rw [arcGraph, SimpleGraph.fromEdgeSet_adj]
    exact ⟨⟨r, rfl⟩, hne r⟩
  have other : ∀ r v z, (arcGraph tail head).Adj v z → s(v, z) ≠ s(tail r, head r) →
      (r ∈ f v ↔ r ∈ f z) := by
    intro r v z hvz hn
    rw [arcGraph, SimpleGraph.fromEdgeSet_adj] at hvz
    obtain ⟨⟨s, hs⟩, -⟩ := hvz
    have hrs : r ≠ s := by
      rintro rfl
      exact hn hs.symm
    rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact keep s r hrs
    · exact (keep s r hrs).symm
  have cross : ∀ r v z (w : (arcGraph tail head).Walk v z),
      arcSign (tail r) (head r) w = (if r ∈ f z then 1 else 0) - (if r ∈ f v then 1 else 0) := by
    intro r v z w
    refine arcSign_eq (fun v => r ∈ f v) ?_ ?_ (other r) w
    · rw [ht]; exact hnot r
    · rw [hh]; exact mem_insert_self _ _
  have acyc : (arcGraph tail head).IsAcyclic := by
    rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
    intro v z hvz
    have hvz' := hvz
    rw [arcGraph, SimpleGraph.fromEdgeSet_adj] at hvz'
    obtain ⟨⟨r, hr⟩, -⟩ := hvz'
    rw [← hr, SimpleGraph.isBridge_iff]
    rintro ⟨w⟩
    have const : ∀ a b, ((arcGraph tail head).deleteEdges {s(tail r, head r)}).Walk a b →
        (r ∈ f a ↔ r ∈ f b) := by
      intro a b w
      induction w with
      | nil => exact Iff.rfl
      | cons hab _ ih =>
        rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hab
        exact (other r _ _ hab.1 hab.2).trans ih
    have k := const _ _ w
    rw [ht, hh] at k
    exact hnot r (k.2 (mem_insert_self _ _))
  have conn : (arcGraph tail head).Connected := by
    refine SimpleGraph.Connected.mk (fun v z => ?_)
    -- an acyclic graph with as many edges as vertices minus one is connected
    obtain ⟨T, hle, -, hT⟩ := SimpleGraph.Connected.exists_isTree_le_of_le_of_isAcyclic
      (G := ⊤) (H := arcGraph tail head) SimpleGraph.connected_top le_top acyc
    have c1 : T.edgeFinset.card + 1 = k + 1 := by
      rw [hT.card_edgeFinset, Fintype.card_fin]
    have c2 : (arcGraph tail head).edgeFinset = Finset.univ.image (fun r => s(tail r, head r)) := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, arcGraph,
          SimpleGraph.fromEdgeSet_adj, mem_image]
        constructor
        · rintro ⟨⟨r, hr⟩, -⟩
          exact ⟨r, mem_univ _, hr⟩
        · rintro ⟨r, -, hr⟩
          refine ⟨⟨r, hr⟩, ?_⟩
          rcases Sym2.eq_iff.1 hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hne r
          · exact (hne r).symm
    have c3 : (arcGraph tail head).edgeFinset.card = k := by
      rw [c2, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    have : (arcGraph tail head).edgeFinset = T.edgeFinset :=
      eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono hle) (by omega)
    have : arcGraph tail head = T := SimpleGraph.edgeFinset_inj.1 this
    rw [this]
    exact hT.connected.preconnected v z
  refine ⟨⟨conn, acyc⟩, hne, hinj, ?_⟩
  intro a w _ r
  rw [cross, fnum _ (hE a).1, fnum _ (hE a).2.1]
  exact (hE a).2.2 r (mem_univ r)

end Tree

end CongruencyTU.NetworkRealizeC

open CongruencyTU CongruencyTU.NetworkRealizeC

theorem solution :
    ∀ {k n : ℕ} (M : Matrix (Fin k) (Fin n) ℤ), IsNetworkMatrix M →
      (treeGraph (realizeC M).1).IsTree ∧
      (∀ u, ((realizeC M).1 u).1 ≠ ((realizeC M).1 u).2) ∧
      Function.Injective (fun u => s(((realizeC M).1 u).1, ((realizeC M).1 u).2)) ∧
      ∀ u a, M u a = pathSign (treeGraph (realizeC M).1) ((realizeC M).1 u)
        ((realizeC M).2 a).1 ((realizeC M).2 a).2 := by
  intro k n M hM
  obtain ⟨tree, arc, ht, hne, hinj, hs⟩ := hM
  have input : IsTreeRealization (W := Fin (k + 1)) M (fun u => (tree u).1) (fun u => (tree u).2)
      (fun a => (arc a).1) (fun a => (arc a).2) :=
    ⟨ht, hne, hinj, fun a w hw u => (hs u a).trans (pathSign_eq ht _ _ _ _ w hw)⟩
  have out := label_spec (realizeAux_spec M _ (realizes_of_tree (by simp) input))
  refine ⟨out.isTree, out.ne, out.inj, fun u a => ?_⟩
  obtain ⟨w, hw⟩ := (out.isTree.connected.preconnected ((realizeC M).2 a).1
    ((realizeC M).2 a).2).exists_isPath
  exact (out.sign a w hw u).trans (pathSign_eq out.isTree _ _ _ _ w hw).symm
