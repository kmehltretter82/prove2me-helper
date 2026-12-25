import Mathlib
import Definitions.Def_CongruencyTU_Core
import Definitions.Def_CongruencyTU_Network

namespace CongruencyTU
namespace NetExt

/-- A function that is constant along edges is constant on reachable pairs. -/
theorem reach_const {V : Type} {G : SimpleGraph V} (φ : V → ℤ)
    (h : ∀ a b, G.Adj a b → φ a = φ b) {v w : V} (hr : G.Reachable v w) : φ v = φ w := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | cons hab _ ih => exact (h _ _ hab).trans ih

theorem mem_edges_of_mem {V : Type} {G : SimpleGraph V} {v w a b : V} (p : G.Walk v w)
    (h : (a, b) ∈ p.darts.map (·.toProd)) : s(a, b) ∈ p.edges := by
  obtain ⟨d, hd, hd'⟩ := List.mem_map.1 h
  refine List.mem_map.2 ⟨d, hd, ?_⟩
  rcases d with ⟨⟨x, y⟩, hxy⟩
  simp only [Prod.mk.injEq] at hd'
  obtain ⟨rfl, rfl⟩ := hd'
  rfl

/-- Along a trail, a potential of the arc `(s, t)` changes by the traversal sign. -/
theorem trail_sign {V : Type} {G : SimpleGraph V} (φ : V → ℤ) (s t : V) (h1 : φ t - φ s = 1)
    (h0 : ∀ a b, G.Adj a b → s(a, b) ≠ s(s, t) → φ a = φ b) {v w : V} (p : G.Walk v w)
    (hp : p.edges.Nodup) :
    ((s, t) ∈ p.darts.map (·.toProd) → φ w - φ v = 1) ∧
    ((t, s) ∈ p.darts.map (·.toProd) → φ w - φ v = -1) ∧
    ((s, t) ∉ p.darts.map (·.toProd) → (t, s) ∉ p.darts.map (·.toProd) → φ w = φ v) := by
  have hne : s ≠ t := by rintro rfl; simp at h1
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hp
    obtain ⟨i1, i2, i3⟩ := ih hp.2
    rw [SimpleGraph.Walk.darts_cons, List.map_cons]
    simp only [List.mem_cons, not_or]
    by_cases he : s(a, b) = s(s, t)
    · have n1 : (s, t) ∉ p.darts.map (·.toProd) := fun h =>
        hp.1 (he ▸ mem_edges_of_mem p h)
      have n2 : (t, s) ∉ p.darts.map (·.toProd) := fun h =>
        hp.1 (by rw [he, Sym2.eq_swap]; exact mem_edges_of_mem p h)
      have hc := i3 n1 n2
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨fun _ => by omega, ?_, fun h => absurd rfl h.1⟩
        rintro (h | h)
        · exact absurd (Prod.mk.inj h).2 hne
        · exact absurd h n2
      · refine ⟨?_, fun _ => by omega, fun _ h => absurd rfl h.1⟩
        rintro (h | h)
        · exact absurd (Prod.mk.inj h).1 hne
        · exact absurd h n1
    · have hc := h0 a b hab he
      refine ⟨?_, ?_, fun h h' => (i3 h.2 h'.2).trans hc.symm⟩
      · rintro (h | h)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact absurd rfl he
        · rw [hc]; exact i1 h
      · rintro (h | h)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact absurd Sym2.eq_swap he
        · rw [hc]; exact i2 h

theorem pathSign_eq {V : Type} {G : SimpleGraph V} (hG : G.Connected) (φ : V → ℤ) (u : V × V)
    (h1 : φ u.2 - φ u.1 = 1)
    (h0 : ∀ a b, G.Adj a b → s(a, b) ≠ s(u.1, u.2) → φ a = φ b) (v w : V) :
    pathSign G u v w = φ w - φ v := by
  have key := fun (p : G.Walk v w) (hp : p.IsPath) =>
    trail_sign φ u.1 u.2 h1 h0 p hp.isTrail.edges_nodup
  unfold pathSign
  split_ifs with c1 c2
  · obtain ⟨p, hp, hm⟩ := c1
    exact ((key p hp).1 hm).symm
  · obtain ⟨p, hp, hm⟩ := c2
    exact ((key p hp).2.1 hm).symm
  · obtain ⟨p, hp⟩ := (hG.preconnected v w).exists_isPath
    have := (key p hp).2.2 (fun h => c1 ⟨p, hp, h⟩) (fun h => c2 ⟨p, hp, h⟩)
    omega

variable {k n : ℕ}

theorem adj_tree {tree : Fin k → Fin (k + 1) × Fin (k + 1)} {a b : Fin (k + 1)}
    (h : (treeGraph tree).Adj a b) : ∃ w, s((tree w).1, (tree w).2) = s(a, b) := by
  unfold treeGraph at h
  rw [SimpleGraph.fromEdgeSet_adj] at h
  exact h.1

/-- Potential data for the submatrix `(I, J)` of `T`: tree arcs `t w → h w`, arcs `p a → q a`,
and for every tree arc `u` a potential `φ u` that jumps by one exactly along `u`. -/
def Net (T : Matrix (Fin k) (Fin n) ℤ) (c : Finset (Fin k) × Finset (Fin n)) : Prop :=
  ∃ (V : Type) (_ : Finite V) (t h : Fin k → V) (p q : Fin n → V) (φ : Fin k → V → ℤ),
    Nat.card V = c.1.card + 1 ∧
    (∀ f : V → Prop, (∀ w ∈ c.1, f (t w) ↔ f (h w)) → ∀ x y, f x → f y) ∧
    (∀ u ∈ c.1, ∀ w ∈ c.1, φ u (h w) - φ u (t w) = if w = u then 1 else 0) ∧
    ∀ u ∈ c.1, ∀ a ∈ c.2, T u a = φ u (q a) - φ u (p a)

/-- A network matrix has potential data. -/
theorem exists_potential {tree : Fin k → Fin (k + 1) × Fin (k + 1)}
    (hT : (treeGraph tree).IsTree) (hne : ∀ u, (tree u).1 ≠ (tree u).2)
    (hinj : Function.Injective (fun u => s((tree u).1, (tree u).2))) (u : Fin k) :
    ∃ φ : Fin (k + 1) → ℤ, ∀ w, φ (tree w).2 - φ (tree w).1 = if w = u then 1 else 0 := by
  classical
  let H := (treeGraph tree) \ SimpleGraph.fromEdgeSet {s((tree u).1, (tree u).2)}
  have hadj : ∀ w, (treeGraph tree).Adj (tree w).1 (tree w).2 := fun w => by
    unfold treeGraph
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨⟨w, rfl⟩, hne w⟩
  have hb : ¬ H.Reachable (tree u).1 (tree u).2 := by
    have := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hT.isAcyclic (hadj u)
    rw [SimpleGraph.isBridge_iff] at this
    exact this
  refine ⟨fun v => if H.Reachable (tree u).2 v then 1 else 0, fun w => ?_⟩
  by_cases hw : w = u
  · subst hw
    have h2 : ¬ H.Reachable (tree w).2 (tree w).1 := fun h => hb h.symm
    simp [h2]
  · have ha : H.Adj (tree w).1 (tree w).2 := by
      refine (SimpleGraph.sdiff_adj _ _ _ _).2 ⟨hadj w, fun h => ?_⟩
      rw [SimpleGraph.fromEdgeSet_adj] at h
      exact hw (hinj h.1)
    have : H.Reachable (tree u).2 (tree w).2 ↔ H.Reachable (tree u).2 (tree w).1 :=
      ⟨fun h => h.trans ha.reachable.symm, fun h => h.trans ha.reachable⟩
    simp [this, hw]

theorem adj_const {tree : Fin k → Fin (k + 1) × Fin (k + 1)} {φ : Fin (k + 1) → ℤ} {u : Fin k}
    (h : ∀ w, φ (tree w).2 - φ (tree w).1 = if w = u then 1 else 0) (a b : Fin (k + 1))
    (hab : (treeGraph tree).Adj a b) (he : s(a, b) ≠ s((tree u).1, (tree u).2)) : φ a = φ b := by
  obtain ⟨w, hw⟩ := adj_tree hab
  have hwu : w ≠ u := by rintro rfl; exact he hw.symm
  have := h w
  rw [if_neg hwu] at this
  rcases Sym2.eq_iff.1 hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2] at this; omega
  · rw [h1, h2] at this; omega

theorem exists_ext {A B X : Type} (e : A → B) (he : Function.Injective e) (x : X) (F : A → X) :
    ∃ F' : B → X, ∀ a, F' (e a) = F a :=
  ⟨Function.extend e F fun _ => x, fun a => he.extend_apply _ _ a⟩

theorem net_of_isNetwork {k' n' : ℕ} (T : Matrix (Fin k) (Fin n) ℤ)
    (c : Finset (Fin k) × Finset (Fin n))
    (eI : Fin k' ≃ {i // i ∈ c.1}) (eJ : Fin n' ≃ {j // j ∈ c.2})
    (hN : IsNetworkMatrix (T.submatrix (fun a => (eI a).1) (fun b => (eJ b).1))) : Net T c := by
  obtain ⟨tree, arc, hT, hne, hinj, hval⟩ := hN
  choose φ hφ using exists_potential hT hne hinj
  have iI : Function.Injective (fun a => (eI a).1) := Subtype.val_injective.comp eI.injective
  have iJ : Function.Injective (fun a => (eJ a).1) := Subtype.val_injective.comp eJ.injective
  obtain ⟨tr, htr⟩ := exists_ext _ iI (0, 0) tree
  obtain ⟨ar, har⟩ := exists_ext _ iJ (0, 0) arc
  obtain ⟨ψ, hψ⟩ := exists_ext _ iI (fun _ => 0) φ
  have sI : ∀ i ∈ c.1, ∃ a, (eI a).1 = i := fun i hi => ⟨eI.symm ⟨i, hi⟩, by simp⟩
  have sJ : ∀ j ∈ c.2, ∃ a, (eJ a).1 = j := fun j hj => ⟨eJ.symm ⟨j, hj⟩, by simp⟩
  have hcard : c.1.card = k' := by simpa using (Fintype.card_congr eI).symm
  refine ⟨Fin (k' + 1), inferInstance, fun w => (tr w).1, fun w => (tr w).2, fun a => (ar a).1,
    fun a => (ar a).2, ψ, by simp [hcard], ?_, ?_, ?_⟩
  · intro f hf x y hx
    obtain ⟨p⟩ := hT.1.preconnected x y
    induction p with
    | nil => exact hx
    | cons hab _ ih =>
      apply ih
      obtain ⟨w, hw⟩ := adj_tree hab
      have h3 := hf _ (eI w).2
      simp only [htr] at h3
      rcases Sym2.eq_iff.1 hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at h3; exact h3.1 hx
      · rw [h1, h2] at h3; exact h3.2 hx
  · intro u hu w hw
    obtain ⟨u, rfl⟩ := sI u hu
    obtain ⟨w, rfl⟩ := sI w hw
    simp only [htr, hψ, hφ]
    exact if_congr iI.eq_iff.symm rfl rfl
  · intro u hu a ha
    obtain ⟨u, rfl⟩ := sI u hu
    obtain ⟨a, rfl⟩ := sJ a ha
    simp only [har, hψ]
    have := hval u a
    rw [Matrix.submatrix_apply] at this
    rw [this]
    exact pathSign_eq hT.1 (φ u) (tree u) (by simpa using hφ u u) (adj_const (hφ u)) _ _

theorem isNetwork_of_net (T : Matrix (Fin k) (Fin n) ℤ)
    (hN : Net T (Finset.univ, Finset.univ)) : IsNetworkMatrix T := by
  obtain ⟨V, hV, t, h, p, q, φ, hcard, hconn, hdual, hval⟩ := hN
  simp only [Finset.card_univ, Fintype.card_fin, Finset.mem_univ, true_imp_iff] at *
  let e : V ≃ Fin (k + 1) := Finite.equivFinOfCardEq hcard
  let tree : Fin k → Fin (k + 1) × Fin (k + 1) := fun w => (e (t w), e (h w))
  have hφ : ∀ u w, (φ u ∘ e.symm) (tree w).2 - (φ u ∘ e.symm) (tree w).1
      = if w = u then 1 else 0 := by
    intro u w; simpa [tree] using hdual u w
  have hne : ∀ u, (tree u).1 ≠ (tree u).2 := by
    intro u hu
    have := hφ u u
    rw [hu] at this
    simp at this
  have hadj : ∀ w, (treeGraph tree).Adj (tree w).1 (tree w).2 := fun w => by
    unfold treeGraph
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨⟨w, rfl⟩, hne w⟩
  have hC : (treeGraph tree).Connected := by
    have : Nonempty (Fin (k + 1)) := ⟨0⟩
    refine SimpleGraph.Connected.mk fun x y => ?_
    have := hconn (fun v => (treeGraph tree).Reachable x (e v))
      (fun w => ⟨fun hr => hr.trans (hadj w).reachable, fun hr => hr.trans (hadj w).reachable.symm⟩)
      (e.symm x) (e.symm y) (by simp)
    simpa using this
  have hA : (treeGraph tree).IsAcyclic := by
    rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
    intro a b hab
    have hr : ¬ ((treeGraph tree) \ SimpleGraph.fromEdgeSet {s(a, b)}).Reachable a b := by
      intro hr
      obtain ⟨u, hu⟩ := adj_tree hab
      have hc := reach_const (φ u ∘ e.symm) (fun x y hxy => by
        obtain ⟨h1, h2⟩ := (SimpleGraph.sdiff_adj _ _ _ _).1 hxy
        refine adj_const (hφ u) x y h1 fun h3 => h2 ?_
        rw [SimpleGraph.fromEdgeSet_adj]
        exact ⟨h3.trans hu, h1.ne⟩) hr
      have h4 := hφ u u
      rw [if_pos rfl] at h4
      rcases Sym2.eq_iff.1 hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at h4; omega
      · rw [h1, h2] at h4; omega
    rw [SimpleGraph.isBridge_iff]
    exact hr
  refine ⟨tree, fun a => (e (p a), e (q a)), ⟨hC, hA⟩, hne, ?_, ?_⟩
  · intro u w huw
    by_contra hcon
    have h1 := hφ u u
    have h2 := hφ u w
    rw [if_pos rfl] at h1
    rw [if_neg (Ne.symm hcon)] at h2
    rcases Sym2.eq_iff.1 huw with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h3, h4] at h1; omega
    · rw [h3, h4] at h1; omega
  · intro u a
    rw [pathSign_eq hC (φ u ∘ e.symm) (tree u) (by simpa using hφ u u) (adj_const (hφ u)), hval]
    simp

/-- Restoring a column that is the potential difference of two vertices. -/
theorem col_add (T : Matrix (Fin k) (Fin n) ℤ) (I : Finset (Fin k)) (J : Finset (Fin n)) (j : Fin n)
    (hN : Net T (I, J.erase j))
    (H : ∀ (V : Type) (t h : Fin k → V) (p q : Fin n → V) (φ : Fin k → V → ℤ), Nonempty V →
      (∀ u ∈ I, ∀ w ∈ I, φ u (h w) - φ u (t w) = if w = u then 1 else 0) →
      (∀ u ∈ I, ∀ a ∈ J.erase j, T u a = φ u (q a) - φ u (p a)) →
      ∃ x y, ∀ u ∈ I, T u j = φ u y - φ u x) : Net T (I, J) := by
  obtain ⟨V, hV, t, h, p, q, φ, hcard, hconn, hdual, hval⟩ := hN
  have : Nonempty V := (Nat.card_pos_iff.1 (by omega)).1
  obtain ⟨x, y, hxy⟩ := H V t h p q φ this hdual hval
  refine ⟨V, hV, t, h, Function.update p j x, Function.update q j y, φ, hcard, hconn, hdual, ?_⟩
  intro u hu a ha
  by_cases haj : a = j
  · subst haj; simpa using hxy u hu
  · simpa [haj] using hval u hu a (Finset.mem_erase.2 ⟨haj, ha⟩)

/-- Restoring a row: a new vertex `none` next to the old vertex `v0`, joined to it by the
new tree arc. -/
theorem row_add (T : Matrix (Fin k) (Fin n) ℤ) (I : Finset (Fin k)) (J : Finset (Fin n)) (i : Fin k)
    (hi : i ∈ I) (hN : Net T (I.erase i, J))
    (H : ∀ (V : Type) (t h : Fin k → V) (p q : Fin n → V) (φ : Fin k → V → ℤ), Nonempty V →
      (∀ u ∈ I.erase i, ∀ w ∈ I.erase i, φ u (h w) - φ u (t w) = if w = u then 1 else 0) →
      (∀ u ∈ I.erase i, ∀ a ∈ J, T u a = φ u (q a) - φ u (p a)) →
      ∃ (v0 : V) (t' h' : Fin k → Option V) (p' q' : Fin n → Option V) (ψ : Option V → ℤ),
        (∀ w ∈ I.erase i, (t' w).getD v0 = t w ∧ (h' w).getD v0 = h w) ∧
        ((t' i = none ∧ h' i = some v0) ∨ (t' i = some v0 ∧ h' i = none)) ∧
        (∀ w ∈ I, ψ (h' w) - ψ (t' w) = if w = i then 1 else 0) ∧
        (∀ a ∈ J, (p' a).getD v0 = p a ∧ (q' a).getD v0 = q a ∧ T i a = ψ (q' a) - ψ (p' a))) :
    Net T (I, J) := by
  obtain ⟨V, hV, t, h, p, q, φ, hcard, hconn, hdual, hval⟩ := hN
  have : Nonempty V := (Nat.card_pos_iff.1 (by omega)).1
  obtain ⟨v0, t', h', p', q', ψ, h1, h2, h3, h4⟩ := H V t h p q φ this hdual hval
  have hπ : (t' i).getD v0 = v0 ∧ (h' i).getD v0 = v0 := by
    rcases h2 with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]
  refine ⟨Option V, inferInstance, t', h', p', q',
    fun u x => if u = i then ψ x else φ u (x.getD v0), ?_, ?_, ?_, ?_⟩
  · have := Finset.card_erase_add_one hi
    rw [Finite.card_option]
    simp only at hcard ⊢
    omega
  · intro f hf x y hx
    simp only at hf hconn
    have hn : f none ↔ f (some v0) := by
      have := hf i hi
      rcases h2 with ⟨a, b⟩ | ⟨a, b⟩
      · rwa [a, b] at this
      · rw [a, b] at this; exact this.symm
    have hg : ∀ x : Option V, f x ↔ f (some (x.getD v0)) := by
      rintro (_ | x)
      · simpa using hn
      · simp
    have := hconn (fun v => f (some v)) (fun w hw => by
      have h5 := hf w (Finset.mem_of_mem_erase hw)
      rw [hg (t' w), hg (h' w), (h1 w hw).1, (h1 w hw).2] at h5
      exact h5) (x.getD v0) (y.getD v0) ((hg x).1 hx)
    exact (hg y).2 this
  · intro u hu w hw
    by_cases hui : u = i
    · subst hui; simpa using h3 w hw
    · have hu' : u ∈ I.erase i := Finset.mem_erase.2 ⟨hui, hu⟩
      simp only [hui, if_false]
      by_cases hwi : w = i
      · subst hwi
        rw [hπ.1, hπ.2, if_neg (Ne.symm hui), sub_self]
      · have hw' : w ∈ I.erase i := Finset.mem_erase.2 ⟨hwi, hw⟩
        rw [(h1 w hw').1, (h1 w hw').2]
        exact hdual u hu' w hw'
  · intro u hu a ha
    obtain ⟨a1, a2, a3⟩ := h4 a ha
    by_cases hui : u = i
    · subst hui; simpa using a3
    · simp only [hui, if_false]
      rw [a1, a2]
      exact hval u (Finset.mem_erase.2 ⟨hui, hu⟩) a ha

theorem entry_cases {T : Matrix (Fin k) (Fin n) ℤ} (hT : T.IsTotallyUnimodular) (i : Fin k)
    (j : Fin n) : T i j = 0 ∨ T i j = 1 ∨ T i j = -1 := by
  obtain ⟨s, hs⟩ := hT.apply i j
  rw [← hs]
  cases s <;> simp

/-- Either all entries vanish or there is a unique nonzero one. -/
theorem sparse_cases {A : Type} [DecidableEq A] (S : Finset A) (g : A → ℤ)
    (h : (S.filter fun x => g x ≠ 0).card ≤ 1) :
    (∀ x ∈ S, g x = 0) ∨ ∃ a ∈ S, g a ≠ 0 ∧ ∀ x ∈ S, x ≠ a → g x = 0 := by
  by_cases h0 : ∀ x ∈ S, g x = 0
  · exact Or.inl h0
  · push Not at h0
    obtain ⟨a, ha, hga⟩ := h0
    refine Or.inr ⟨a, ha, hga, fun x hx hxa => ?_⟩
    by_contra hgx
    exact hxa (Finset.card_le_one.1 h x (Finset.mem_filter.2 ⟨hx, hgx⟩) a
      (Finset.mem_filter.2 ⟨ha, hga⟩))

theorem net_step {T : Matrix (Fin k) (Fin n) ℤ} (hT : T.IsTotallyUnimodular)
    {c c' : Finset (Fin k) × Finset (Fin n)} (hs : DelStep T c c') (hN : Net T c') : Net T c := by
  classical
  cases hs with
  | colSparse I J j hj hc =>
    refine col_add T I J j hN fun V t h p q φ ⟨v⟩ hdual _ => ?_
    rcases sparse_cases I (fun i => T i j) hc with h0 | ⟨i, hi, hne, h0⟩
    · exact ⟨v, v, fun u hu => by simpa using h0 u hu⟩
    · rcases entry_cases hT i j with he | he | he
      · exact absurd he hne
      · refine ⟨t i, h i, fun u hu => ?_⟩
        rw [hdual u hu i hi]
        by_cases hui : u = i
        · subst hui; simpa using he
        · rw [if_neg (Ne.symm hui)]; exact h0 u hu hui
      · refine ⟨h i, t i, fun u hu => ?_⟩
        have := hdual u hu i hi
        by_cases hui : u = i
        · subst hui; rw [if_pos rfl] at this; omega
        · rw [if_neg (Ne.symm hui)] at this
          have := h0 u hu hui
          omega
  | colRepeat I J j j' hj hj' hne hc =>
    refine col_add T I J j hN fun V t h p q φ _ _ hval => ?_
    have hm : j' ∈ J.erase j := Finset.mem_erase.2 ⟨hne, hj'⟩
    rcases hc with hc | hc
    · exact ⟨p j', q j', fun u hu => by rw [← hc u hu]; exact hval u hu j' hm⟩
    · refine ⟨q j', p j', fun u hu => ?_⟩
      have h1 := hc u hu
      have h2 := hval u hu j' hm
      omega
  | rowSparse I J i hi hc =>
    refine row_add T I J i hi hN fun V t h p q φ ⟨v⟩ hdual _ => ?_
    -- the new arc is pendant: `v0 → none`, with potential the indicator of `none`
    have pend : ∀ v0 : V, ∀ p' q' : Fin n → Option V,
        (∀ a ∈ J, (p' a).getD v0 = p a ∧ (q' a).getD v0 = q a ∧
          T i a = (q' a).elim 1 (fun _ => 0) - (p' a).elim 1 (fun _ => 0)) →
        ∃ (v0 : V) (t' h' : Fin k → Option V) (p' q' : Fin n → Option V) (ψ : Option V → ℤ),
          (∀ w ∈ I.erase i, (t' w).getD v0 = t w ∧ (h' w).getD v0 = h w) ∧
          ((t' i = none ∧ h' i = some v0) ∨ (t' i = some v0 ∧ h' i = none)) ∧
          (∀ w ∈ I, ψ (h' w) - ψ (t' w) = if w = i then 1 else 0) ∧
          (∀ a ∈ J, (p' a).getD v0 = p a ∧ (q' a).getD v0 = q a ∧
            T i a = ψ (q' a) - ψ (p' a)) := by
      intro v0 p' q' hpq
      refine ⟨v0, Function.update (fun w => some (t w)) i (some v0),
        Function.update (fun w => some (h w)) i none, p', q',
        fun x => x.elim 1 (fun _ => 0), ?_, Or.inr (by simp), ?_, hpq⟩
      · intro w hw
        simp [Finset.ne_of_mem_erase hw]
      · intro w _
        by_cases hwi : w = i
        · subst hwi; simp
        · simp [hwi]
    rcases sparse_cases J (fun j => T i j) hc with h0 | ⟨b, hb, hne, h0⟩
    · exact pend v (fun a => some (p a)) (fun a => some (q a))
        fun a ha => ⟨rfl, rfl, by simpa using h0 a ha⟩
    · rcases entry_cases hT i b with he | he | he
      · exact absurd he hne
      · refine pend (q b) (fun a => some (p a)) (Function.update (fun a => some (q a)) b none)
          fun a ha => ?_
        by_cases hab : a = b
        · subst hab; simp [he]
        · have := h0 a ha hab
          simp [hab, this]
      · refine pend (p b) (Function.update (fun a => some (p a)) b none) (fun a => some (q a))
          fun a ha => ?_
        by_cases hab : a = b
        · subst hab; simp [he]
        · have := h0 a ha hab
          simp [hab, this]
  | rowRepeat I J i l hi hl hne hc =>
    refine row_add T I J i hi hN fun V t h p q φ _ hdual hval => ?_
    have hm : l ∈ I.erase i := Finset.mem_erase.2 ⟨hne, hl⟩
    -- arc `l` is subdivided: `t l → none`, and the new arc joins `none` and `h l`
    have hll := hdual l hm l hm
    rw [if_pos rfl] at hll
    rcases hc with hc | hc
    · refine ⟨h l, Function.update (fun w => some (t w)) i none,
        Function.update (Function.update (fun w => some (h w)) l none) i (some (h l)),
        fun a => some (p a), fun a => some (q a), fun x => x.elim (φ l (t l)) (φ l),
        ?_, Or.inl (by simp), ?_, ?_⟩
      · intro w hw
        have hwi := Finset.ne_of_mem_erase hw
        by_cases hwl : w = l
        · subst hwl; simp [hwi]
        · simp [hwi, hwl]
      · intro w hw
        by_cases hwi : w = i
        · subst hwi; simpa using hll
        · by_cases hwl : w = l
          · subst hwl; simp [hwi]
          · have := hdual l hm w (Finset.mem_erase.2 ⟨hwi, hw⟩)
            simpa [hwi, hwl] using this
      · intro a ha
        refine ⟨rfl, rfl, ?_⟩
        rw [← hc a ha]
        exact hval l hm a ha
    · refine ⟨h l, Function.update (fun w => some (t w)) i (some (h l)),
        Function.update (Function.update (fun w => some (h w)) l none) i none,
        fun a => some (p a), fun a => some (q a),
        fun x => x.elim (-φ l (t l)) (fun v => -φ l v),
        ?_, Or.inr (by simp), ?_, ?_⟩
      · intro w hw
        have hwi := Finset.ne_of_mem_erase hw
        by_cases hwl : w = l
        · subst hwl; simp [hwi]
        · simp [hwi, hwl]
      · intro w hw
        by_cases hwi : w = i
        · subst hwi
          simp only [Function.update_self, Option.elim, if_true]
          omega
        · by_cases hwl : w = l
          · subst hwl; simp [hwi]
          · have := hdual l hm w (Finset.mem_erase.2 ⟨hwi, hw⟩)
            rw [if_neg hwl] at this
            simp only [Function.update_of_ne hwi, Function.update_of_ne hwl, Option.elim,
              if_neg hwi]
            omega
      · intro a ha
        refine ⟨rfl, rfl, ?_⟩
        have h1 := hc a ha
        have h2 := hval l hm a ha
        simp only [Option.elim]
        omega

end NetExt
end CongruencyTU

open CongruencyTU

theorem solution :
    ∀ {k n k' n' : ℕ} (T : Matrix (Fin k) (Fin n) ℤ), T.IsTotallyUnimodular →
      ∀ c : Finset (Fin k) × Finset (Fin n), DelReachable T c →
      ∀ (eI : Fin k' ≃ {i // i ∈ c.1}) (eJ : Fin n' ≃ {j // j ∈ c.2}),
        IsNetworkMatrix (T.submatrix (fun a => (eI a).1) (fun b => (eJ b).1)) →
        IsNetworkMatrix T := by
  intro k n k' n' T hT c hr eI eJ hN
  have h0 : NetExt.Net T c := NetExt.net_of_isNetwork T c eI eJ hN
  have key : ∀ x, Relation.ReflTransGen (DelStep T) x c → NetExt.Net T x := by
    intro x hx
    induction hx using Relation.ReflTransGen.head_induction_on with
    | refl => exact h0
    | head hs _ ih => exact NetExt.net_step hT hs ih
  exact NetExt.isNetwork_of_net T (key _ hr)
