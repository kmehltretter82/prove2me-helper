import Mathlib
import Definitions.Def_CongruencyTU_Machine
import Definitions.Def_CongruencyTU_Instance
import Definitions.Def_CongruencyTU_Seymour
import Theorems.Thm_CongruencyTU_Seymour_irreducible_cases
import Theorems.Thm_CongruencyTU_Seymour_irreducible_sum3_of_split
import Theorems.Thm_CongruencyTU_Seymour_pivot_core
import Theorems.Thm_CongruencyTU_Seymour_decomp_extend
import Theorems.Thm_CongruencyTU_Seymour_network_extend

namespace CongruencyTU
namespace SK

section PartT

theorem T.exists_core_of_reach {k n : ℕ} (S : Matrix (Fin k) (Fin n) ℤ) :
    ∀ (m : ℕ) (c : Finset (Fin k) × Finset (Fin n)), c.1.card + c.2.card = m →
      DelReachable S c → ∃ c', IsCore S c' := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro c hm hc
    by_cases hs : ∀ c', ¬ DelStep S c c'
    · exact ⟨c, hc, hs⟩
    · push Not at hs
      obtain ⟨c', h'⟩ := hs
      have hlt : c'.1.card + c'.2.card < c.1.card + c.2.card := by
        cases h' with
        | rowSparse I J i hi h => have := Finset.card_erase_lt_of_mem hi; simp only; omega
        | colSparse I J j hj h => have := Finset.card_erase_lt_of_mem hj; simp only; omega
        | rowRepeat I J i i' hi hi' hne h =>
          have := Finset.card_erase_lt_of_mem hi; simp only; omega
        | colRepeat I J j j' hj hj' hne h =>
          have := Finset.card_erase_lt_of_mem hj; simp only; omega
      exact ih _ (hm ▸ hlt) c' rfl (Relation.ReflTransGen.tail hc h')

/-- L1: a core exists. -/
theorem core_exists {k n : ℕ} (S : Matrix (Fin k) (Fin n) ℤ) : ∃ c, IsCore S c :=
  T.exists_core_of_reach S _ (Finset.univ, Finset.univ) rfl Relation.ReflTransGen.refl

theorem T.card_filter_le {m m' : ℕ} (J : Finset (Fin m)) (e : Fin m' ≃ {j // j ∈ J})
    (P : Fin m → Prop) [DecidablePred P]
    (h : (Finset.univ.filter fun b => P (e b).1).card ≤ 1) : (J.filter P).card ≤ 1 := by
  refine le_trans (le_trans (Finset.card_le_card ?_)
    (Finset.card_image_le (f := fun b => (e b).1))) h
  intro j hj
  obtain ⟨hj, hP⟩ := Finset.mem_filter.1 hj
  refine Finset.mem_image.2 ⟨e.symm ⟨j, hj⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · rw [Equiv.apply_symm_apply]; exact hP
  · rw [Equiv.apply_symm_apply]

theorem T.forall_mem {m m' : ℕ} (J : Finset (Fin m)) (e : Fin m' ≃ {j // j ∈ J})
    (P : Fin m → Prop) (h : ∀ b ∈ (Finset.univ : Finset (Fin m')), P (e b).1) :
    ∀ j ∈ J, P j := by
  intro j hj
  have := h (e.symm ⟨j, hj⟩) (Finset.mem_univ _)
  rwa [Equiv.apply_symm_apply] at this

/-- L2: the submatrix of a core is irreducible. -/
theorem core_irred {k n : ℕ} (S : Matrix (Fin k) (Fin n) ℤ) (c : Finset (Fin k) × Finset (Fin n))
    (hc : IsCore S c) {k' n' : ℕ} (eI : Fin k' ≃ {i // i ∈ c.1}) (eJ : Fin n' ≃ {j // j ∈ c.2}) :
    ∀ c', ¬ DelStep (S.submatrix (fun a => (eI a).1) (fun b => (eJ b).1))
      (Finset.univ, Finset.univ) c' := by
  intro c' h'
  cases h' with
  | rowSparse _ _ i hi h =>
    exact hc.2 _ (DelStep.rowSparse c.1 c.2 (eI i).1 (eI i).2
      (T.card_filter_le c.2 eJ (fun j => S (eI i).1 j ≠ 0) h))
  | colSparse _ _ j hj h =>
    exact hc.2 _ (DelStep.colSparse c.1 c.2 (eJ j).1 (eJ j).2
      (T.card_filter_le c.1 eI (fun i => S i (eJ j).1 ≠ 0) h))
  | rowRepeat _ _ i i' hi hi' hne h =>
    exact hc.2 _ (DelStep.rowRepeat c.1 c.2 (eI i).1 (eI i').1 (eI i).2 (eI i').2
      (fun h0 => hne (eI.injective (Subtype.ext h0)))
      (h.imp (T.forall_mem c.2 eJ (fun j => S (eI i').1 j = S (eI i).1 j))
        (T.forall_mem c.2 eJ (fun j => S (eI i').1 j = -S (eI i).1 j))))
  | colRepeat _ _ j j' hj hj' hne h =>
    exact hc.2 _ (DelStep.colRepeat c.1 c.2 (eJ j).1 (eJ j').1 (eJ j).2 (eJ j').2
      (fun h0 => hne (eJ.injective (Subtype.ext h0)))
      (h.imp (T.forall_mem c.1 eI (fun i => S i (eJ j').1 = S i (eJ j).1))
        (T.forall_mem c.1 eI (fun i => S i (eJ j').1 = -S i (eJ j).1))))

theorem T.delStep_transpose {k n : ℕ} (S : Matrix (Fin k) (Fin n) ℤ)
    {c c' : Finset (Fin k) × Finset (Fin n)} (h : DelStep S c c') :
    DelStep S.transpose (c.2, c.1) (c'.2, c'.1) := by
  cases h with
  | rowSparse I J i hi h => exact DelStep.colSparse J I i hi h
  | colSparse I J j hj h => exact DelStep.rowSparse J I j hj h
  | rowRepeat I J i i' hi hi' hne h => exact DelStep.colRepeat J I i i' hi hi' hne h
  | colRepeat I J j j' hj hj' hne h => exact DelStep.rowRepeat J I j j' hj hj' hne h

/-- L3: deletions transpose. -/
theorem delReachable_transpose {k n : ℕ} (S : Matrix (Fin k) (Fin n) ℤ)
    (c : Finset (Fin k) × Finset (Fin n)) (h : DelReachable S c) :
    DelReachable S.transpose (c.2, c.1) :=
  Relation.ReflTransGen.lift (fun c : Finset (Fin k) × Finset (Fin n) => (c.2, c.1))
    (fun _ _ h' => T.delStep_transpose S h') _ _ h

theorem T.range_comp {m m' : ℕ} (J : Finset (Fin m)) (e : Fin m' ≃ {j // j ∈ J})
    (σ : Fin 5 → Fin m') (hσ : Set.range σ = ((Finset.univ : Finset (Fin m')) : Set (Fin m'))) :
    Set.range (fun a => (e (σ a)).1) = (J : Set (Fin m)) := by
  ext j
  constructor
  · rintro ⟨a, rfl⟩
    exact (e (σ a)).2
  · intro hj
    have h1 : e.symm ⟨j, hj⟩ ∈ Set.range σ := by
      rw [hσ]; exact Finset.mem_coe.2 (Finset.mem_univ _)
    obtain ⟨a, ha⟩ := h1
    refine ⟨a, ?_⟩
    simp only [ha, Equiv.apply_symm_apply]

/-- L4: `ReducesTo` passes from the submatrix of a core to the matrix. -/
theorem reducesTo_of_core {k n : ℕ} (S : Matrix (Fin k) (Fin n) ℤ)
    (c : Finset (Fin k) × Finset (Fin n)) (hc : DelReachable S c)
    {k' n' : ℕ} (eI : Fin k' ≃ {i // i ∈ c.1}) (eJ : Fin n' ≃ {j // j ∈ c.2})
    (hirr : ∀ c', ¬ DelStep (S.submatrix (fun a => (eI a).1) (fun b => (eJ b).1))
      (Finset.univ, Finset.univ) c')
    (M : Matrix (Fin 5) (Fin 5) ℤ)
    (h : ReducesTo (S.submatrix (fun a => (eI a).1) (fun b => (eJ b).1)) M) :
    ReducesTo S M := by
  obtain ⟨c₀, h0, σ, τ, hσ, hτ, hσr, hτr, s, t, hs, ht, hM⟩ := h
  rcases Relation.ReflTransGen.cases_head h0 with h1 | ⟨c', h1, -⟩
  · subst h1
    exact ⟨c, hc, fun a => (eI (σ a)).1, fun b => (eJ (τ b)).1,
      Subtype.val_injective.comp (eI.injective.comp hσ),
      Subtype.val_injective.comp (eJ.injective.comp hτ),
      T.range_comp c.1 eI σ hσr, T.range_comp c.2 eJ τ hτr, s, t, hs, ht, hM⟩
  · exact absurd h1 (hirr c')

/-- L5: pivoting commutes with injective submatrices. -/
theorem pivot_submatrix {k n k' n' : ℕ} (S : Matrix (Fin k) (Fin n) ℤ)
    (f : Fin k' → Fin k) (g : Fin n' → Fin n) (hf : Function.Injective f)
    (hg : Function.Injective g) (a : Fin k') (b : Fin n') :
    (pivot S (f a) (g b)).submatrix f g = pivot (S.submatrix f g) a b := by
  ext i' j'
  simp only [pivot, Matrix.submatrix_apply, Matrix.of_apply, hf.eq_iff, hg.eq_iff]

end PartT

section PartR

/-- `2 × 2` minors of a rational matrix of rank at most 1 vanish. -/
private theorem SKR_minor {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℚ) (hr : A.rank ≤ 1) (i p : ι) (j q : κ) :
    A i j * A p q = A i q * A p j := by
  unfold Matrix.rank at hr
  obtain ⟨v, hv⟩ := finrank_le_one_iff.1 hr
  have key : ∀ j, ∃ c : ℚ, ∀ i, A i j = c * v.1 i := by
    intro j
    obtain ⟨c, hc⟩ := hv ⟨A.mulVecLin (Pi.single j 1), LinearMap.mem_range_self _ _⟩
    refine ⟨c, fun i => ?_⟩
    have h := congrFun (congrArg Subtype.val hc) i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at h
    exact h.symm
  obtain ⟨a, ha⟩ := key j
  obtain ⟨b, hb⟩ := key q
  rw [ha, hb, hb, ha]
  ring

/-- L6 (R1): a TU matrix of rank at most 1 is an outer product of integer vectors. -/
theorem rank_one_form {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (D : Matrix ι κ ℤ) (hD : D.IsTotallyUnimodular)
    (hr : (D.map (Int.cast : ℤ → ℚ)).rank ≤ 1) :
    ∃ (u : ι → ℤ) (v : κ → ℤ), ∀ i j, D i j = u i * v j := by
  by_cases h0 : ∀ i j, D i j = 0
  · exact ⟨0, 0, fun i j => by simp [h0 i j]⟩
  push Not at h0
  obtain ⟨p, q, hpq⟩ := h0
  have hsq : D p q * D p q = 1 := by
    obtain ⟨s, hs⟩ := hD.apply p q
    cases s <;> simp_all [← hs]
  refine ⟨fun i => D p q * D i q, fun j => D p j, fun i j => ?_⟩
  have h : D i j * D p q = D i q * D p j := by
    have := SKR_minor _ hr i p j q
    simp only [Matrix.map_apply] at this
    exact_mod_cast this
  linear_combination D p q * h - D i j * hsq

/-- L8 (R2): a pivot on a `±1` entry lowers the rank of a matrix by at least one. -/
theorem rank_pivot_drop {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (D : Matrix ι κ ℤ) (p : ι) (q : κ) (hpq : D p q = 1 ∨ D p q = -1)
    (hr : (D.map (Int.cast : ℤ → ℚ)).rank ≤ 2) :
    ((Matrix.of fun i j => D i j - D p q * D i q * D p j : Matrix ι κ ℤ).map
      (Int.cast : ℤ → ℚ)).rank ≤ 1 := by
  have hsq : (D p q : ℚ) * D p q = 1 := by
    rcases hpq with h | h <;> simp [h]
  have hne : (D p q : ℚ) ≠ 0 := by
    rcases hpq with h | h <;> simp [h]
  have hcol : ∀ j, (fun i => (D i j : ℚ)) ∈
      LinearMap.range (D.map (Int.cast : ℤ → ℚ)).mulVecLin := by
    intro j
    refine ⟨Pi.single j 1, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    rfl
  rw [Matrix.rank_eq_finrank_span_cols]
  unfold Matrix.rank at hr
  refine Nat.le_of_lt_succ (lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt ?_) hr)
  refine lt_of_le_of_ne (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨j, rfl⟩
    have h := Submodule.sub_mem _ (hcol j)
      (Submodule.smul_mem _ ((D p q : ℚ) * D p j) (hcol q))
    refine (congrArg (· ∈ _) ?_).mp h
    funext i
    simp [Matrix.col]
    ring
  · intro he
    have hle : Submodule.span ℚ (Set.range ((Matrix.of fun i j =>
        D i j - D p q * D i q * D p j : Matrix ι κ ℤ).map (Int.cast : ℤ → ℚ)).col) ≤
        LinearMap.ker (LinearMap.proj p : (ι → ℚ) →ₗ[ℚ] ℚ) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply, Matrix.col_apply,
        Matrix.map_apply, Matrix.of_apply]
      push_cast
      linear_combination -(D p j : ℚ) * hsq
    have hq := hcol q
    rw [← he] at hq
    exact hne (hle hq)

end PartR

section PartW
open Matrix

/-- Splitting `Fin k` into a finset and its complement. -/
theorem SKW_split {k : ℕ} (I : Finset (Fin k)) :
    ∃ s : Fin I.card ⊕ Fin Iᶜ.card ≃ Fin k,
      (∀ a, s (Sum.inl a) ∈ I) ∧ (∀ b, s (Sum.inr b) ∉ I) := by
  refine ⟨(Equiv.sumCongr I.equivFin.symm (Iᶜ.equivFin.symm.trans
    (Equiv.subtypeEquivRight (fun x => Finset.mem_compl)))).trans
    (Equiv.sumCompl (fun x => x ∈ I)), fun a => ?_, fun b => ?_⟩
  · exact (I.equivFin.symm a).2
  · exact Finset.mem_compl.1 (Iᶜ.equivFin.symm b).2

/-- L7: a split in product form gives a kind-3 decomposition (wrapper around child B). -/
theorem sum3_of_PF {k n : ℕ} (C : Matrix (Fin k) (Fin n) ℤ) (hT : C.IsTotallyUnimodular)
    (hirr : ∀ c', ¬ DelStep C (Finset.univ, Finset.univ) c')
    (I : Finset (Fin k)) (J : Finset (Fin n)) (u g : Fin k → ℤ) (v h : Fin n → ℤ)
    (h1 : ∀ i ∈ I, ∀ j ∉ J, C i j = u i * v j) (h2 : ∀ i ∉ I, ∀ j ∈ J, C i j = g i * h j)
    (hs1 : 4 ≤ I.card + J.card) (hs2 : 4 ≤ Iᶜ.card + Jᶜ.card) :
    ∃ d : Decomp k n, d.kind = 3 ∧ d.IsSumOf C := by
  obtain ⟨s, hs, hs'⟩ := SKW_split I
  obtain ⟨t, ht, ht'⟩ := SKW_split J
  refine Seymour.irreducible_sum3_of_split C hT hirr s.symm t.symm
    (fun a b => C (s (Sum.inl a)) (t (Sum.inl b))) (fun a b => C (s (Sum.inr a)) (t (Sum.inr b)))
    (fun a => u (s (Sum.inl a))) (fun b => v (t (Sum.inr b)))
    (fun a => g (s (Sum.inr a))) (fun b => h (t (Sum.inl b))) ?_ hs1 hs2
  intro i j
  obtain ⟨x, rfl⟩ := s.surjective i
  obtain ⟨y, rfl⟩ := t.surjective j
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases x with a | a <;> rcases y with b | b
  · rfl
  · exact h1 _ (hs a) _ (ht' b)
  · exact h2 _ (hs' a) _ (ht b)
  · rfl

end PartW

section PartS

/-- A TU block of rank at most 1 has product form. -/
theorem SKS_pf {k n : ℕ} (C : Matrix (Fin k) (Fin n) ℤ) (hT : C.IsTotallyUnimodular)
    (P : Fin k → Prop) (Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q]
    {_ : Fintype {j // Q j}}
    (hr : ((C.submatrix (fun i : {i // P i} => i.1) (fun j : {j // Q j} => j.1)).map
      (Int.cast : ℤ → ℚ)).rank ≤ 1) :
    ∃ (u : Fin k → ℤ) (v : Fin n → ℤ), ∀ i, P i → ∀ j, Q j → C i j = u i * v j := by
  obtain ⟨u, v, huv⟩ := rank_one_form _ (hT.submatrix _ _) hr
  refine ⟨fun i => if h : P i then u ⟨i, h⟩ else 0, fun j => if h : Q j then v ⟨j, h⟩ else 0, ?_⟩
  intro i hi j hj
  simp only [dif_pos hi, dif_pos hj]
  exact huv ⟨i, hi⟩ ⟨j, hj⟩

/-- An integer matrix of rational rank 0 is zero. -/
theorem SKS_zero {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (D : Matrix ι κ ℤ)
    (hr : (D.map (Int.cast : ℤ → ℚ)).rank = 0) (i : ι) (j : κ) : D i j = 0 := by
  have h1 : LinearMap.range (D.map (Int.cast : ℤ → ℚ)).mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.1 hr
  have h2 : (D.map (Int.cast : ℤ → ℚ)).mulVecLin (Pi.single j 1) = 0 := by
    rw [LinearMap.range_eq_bot.1 h1]; rfl
  have h3 := congrFun h2 i
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at h3
  have h4 : ((D i j : ℤ) : ℚ) = 0 := h3
  exact_mod_cast h4

/-- Nonzero entries of a TU matrix are `±1`. -/
theorem SKS_entry {k n : ℕ} (C : Matrix (Fin k) (Fin n) ℤ) (hT : C.IsTotallyUnimodular)
    (p : Fin k) (q : Fin n) (h : C p q ≠ 0) : C p q = 1 ∨ C p q = -1 := by
  obtain ⟨s, hs⟩ := hT.apply p q
  rw [← hs] at h ⊢
  cases s <;> simp_all

/-- L9: the (2,0) case: one pivot. The lower-left block is zero, the upper-right block has
rank at most 2. -/
theorem pivot20 {k n : ℕ} (C : Matrix (Fin k) (Fin n) ℤ) (hT : C.IsTotallyUnimodular)
    (hirr : ∀ c', ¬ DelStep C (Finset.univ, Finset.univ) c')
    (I : Finset (Fin k)) (J : Finset (Fin n))
    (hs1 : 4 ≤ I.card + J.card) (hs2 : 4 ≤ Iᶜ.card + Jᶜ.card)
    (hD2 : ∀ i ∉ I, ∀ j ∈ J, C i j = 0)
    (hr : ((C.submatrix (fun i : {i // i ∈ I} => i.1) (fun j : {j // j ∉ J} => j.1)).map
            (Int.cast : ℤ → ℚ)).rank ≤ 2)
    (p : Fin k) (q : Fin n) (hp : p ∈ I) (hq : q ∉ J) (hpq : C p q ≠ 0) :
    ∃ d : Decomp k n, d.kind = 3 ∧ d.IsSumOf (pivot C p q) := by
  obtain ⟨hMT, hMc⟩ := Seymour.pivot_core C hT p q hpq
  have hMirr := (hMc (Finset.univ, Finset.univ) (Finset.mem_univ _) (Finset.mem_univ _)
    ⟨Relation.ReflTransGen.refl, hirr⟩).2
  have hG := rank_pivot_drop
    (C.submatrix (fun i : {i // i ∈ I} => i.1) (fun j : {j // j ∉ J} => j.1))
    ⟨p, hp⟩ ⟨q, hq⟩ (SKS_entry C hT p q hpq) hr
  have hM1 : (((pivot C p q).submatrix (fun i : {i // i ∈ I.erase p} => i.1)
      (fun j : {j // j ∉ insert q J} => j.1)).map (Int.cast : ℤ → ℚ)).rank ≤ 1 := by
    refine le_trans (le_of_eq ?_) ((Matrix.rank_submatrix_le _
      (fun i : {i // i ∈ I.erase p} => (⟨i.1, Finset.mem_of_mem_erase i.2⟩ : {i // i ∈ I}))
      (fun j : {j // j ∉ insert q J} =>
        (⟨j.1, fun h => j.2 (Finset.mem_insert_of_mem h)⟩ : {j // j ∉ J}))).trans hG)
    congr 1
    ext ⟨a, ha⟩ ⟨b, hb⟩
    have ha' : a ≠ p := Finset.ne_of_mem_erase ha
    have hb' : b ≠ q := fun h => hb (h ▸ Finset.mem_insert_self _ _)
    simp [pivot, ha', hb']
  obtain ⟨u, v, huv⟩ := SKS_pf (pivot C p q) hMT (fun i => i ∈ I.erase p)
    (fun j => j ∉ insert q J) hM1
  have c1 := Finset.card_erase_of_mem hp
  have c2 := Finset.card_insert_of_notMem hq
  have c3 : 0 < I.card := Finset.card_pos.2 ⟨p, hp⟩
  have c4 := Finset.card_le_univ I
  have c5 := Finset.card_le_univ (insert q J)
  have c6 := Finset.card_compl I
  have c7 := Finset.card_compl J
  have c8 := Finset.card_compl (I.erase p)
  have c9 := Finset.card_compl (insert q J)
  refine sum3_of_PF (pivot C p q) hMT hMirr (I.erase p) (insert q J) u
    (fun i => if i = p then 1 else -C i q) v (fun j => pivot C p q p j) huv ?_
    (by omega) (by omega)
  intro a ha b hb
  by_cases hap : a = p
  · subst hap
    simp
  · have haI : a ∉ I := fun h => ha (Finset.mem_erase.2 ⟨hap, h⟩)
    by_cases hbq : b = q
    · subst hbq
      simp [pivot, hap]
      ring
    · have hbJ : b ∈ J := (Finset.mem_insert.1 hb).resolve_left hbq
      simp [pivot, hap, hbq, hD2 a haI b hbJ]
      ring

/-- L10: a split of rank sum at most 2 gives a kind-3 sum of `C` or of one pivot of `C`. -/
theorem split_cases {k n : ℕ} (C : Matrix (Fin k) (Fin n) ℤ) (hT : C.IsTotallyUnimodular)
    (hirr : ∀ c', ¬ DelStep C (Finset.univ, Finset.univ) c')
    (I : Finset (Fin k)) (J : Finset (Fin n))
    (hs1 : 4 ≤ I.card + J.card) (hs2 : 4 ≤ Iᶜ.card + Jᶜ.card)
    (hr : ((C.submatrix (fun i : {i // i ∈ I} => i.1) (fun j : {j // j ∉ J} => j.1)).map
            (Int.cast : ℤ → ℚ)).rank +
          ((C.submatrix (fun i : {i // i ∉ I} => i.1) (fun j : {j // j ∈ J} => j.1)).map
            (Int.cast : ℤ → ℚ)).rank ≤ 2) :
    (∃ d : Decomp k n, d.kind = 3 ∧ d.IsSumOf C) ∨
    ∃ p q, C p q ≠ 0 ∧ ∃ d : Decomp k n, d.kind = 3 ∧ d.IsSumOf (pivot C p q) := by
  set D1 := C.submatrix (fun i : {i // i ∈ I} => i.1) (fun j : {j // j ∉ J} => j.1) with hD1
  set D2 := C.submatrix (fun i : {i // i ∉ I} => i.1) (fun j : {j // j ∈ J} => j.1) with hD2
  by_cases h1 : (D1.map (Int.cast : ℤ → ℚ)).rank ≤ 1
  · by_cases h2 : (D2.map (Int.cast : ℤ → ℚ)).rank ≤ 1
    · obtain ⟨u, v, huv⟩ := SKS_pf C hT (fun i => i ∈ I) (fun j => j ∉ J) h1
      obtain ⟨g, h, hgh⟩ := SKS_pf C hT (fun i => i ∉ I) (fun j => j ∈ J) h2
      exact Or.inl (sum3_of_PF C hT hirr I J u g v h huv hgh hs1 hs2)
    · right
      have hz : ∀ i ∈ I, ∀ j ∉ J, C i j = 0 := fun i hi j hj =>
        SKS_zero D1 (by omega) ⟨i, hi⟩ ⟨j, hj⟩
      have hne : ∃ i j, D2 i j ≠ 0 := by
        by_contra hcon
        push Not at hcon
        have h0 : D2.map (Int.cast : ℤ → ℚ) = 0 := by
          ext i j
          simp [hcon i j]
        rw [h0, Matrix.rank_zero] at h2
        omega
      obtain ⟨⟨p, hp⟩, ⟨q, hq⟩, hpq⟩ := hne
      refine ⟨p, q, hpq, pivot20 C hT hirr Iᶜ Jᶜ hs2 (by simpa using hs1) ?_ ?_ p q
        (Finset.mem_compl.2 hp) (fun h => Finset.mem_compl.1 h hq) hpq⟩
      · intro i hi j hj
        exact hz i (by simpa using hi) j (by simpa using hj)
      · exact (Matrix.rank_submatrix_le (D2.map (Int.cast : ℤ → ℚ))
          (fun i : {i // i ∈ Iᶜ} => (⟨i.1, Finset.mem_compl.1 i.2⟩ : {i // i ∉ I}))
          (fun j : {j // j ∉ Jᶜ} => (⟨j.1, by simpa using j.2⟩ : {j // j ∈ J}))).trans
          (by omega)
  · right
    have hz : ∀ i ∉ I, ∀ j ∈ J, C i j = 0 := fun i hi j hj =>
      SKS_zero D2 (by omega) ⟨i, hi⟩ ⟨j, hj⟩
    have hne : ∃ i j, D1 i j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have h0 : D1.map (Int.cast : ℤ → ℚ) = 0 := by
        ext i j
        simp [hcon i j]
      rw [h0, Matrix.rank_zero] at h1
      omega
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩, hpq⟩ := hne
    exact ⟨p, q, hpq, pivot20 C hT hirr I J hs1 hs2 hz ((Nat.le_add_right _ _).trans hr) p q hp hq hpq⟩

end PartS

theorem main {k n : ℕ} (S : Matrix (Fin k) (Fin n) ℤ) (hS : S.IsTotallyUnimodular) :
    SeymourCase1 S ∨ SeymourCase2 S ∨ SeymourCase3 S ∨ SeymourCase4 S := by
  obtain ⟨c, hc⟩ := core_exists S
  let eI : Fin c.1.card ≃ {i // i ∈ c.1} := (c.1.equivFin).symm
  let eJ : Fin c.2.card ≃ {j // j ∈ c.2} := (c.2.equivFin).symm
  have hCtu : (S.submatrix (fun a => (eI a).1) (fun b => (eJ b).1)).IsTotallyUnimodular :=
    hS.submatrix _ _
  have hirr := core_irred S c hc eI eJ
  have hinjI : Function.Injective (fun a => (eI a).1) :=
    fun a b h => eI.injective (Subtype.ext h)
  have hinjJ : Function.Injective (fun a => (eJ a).1) :=
    fun a b h => eJ.injective (Subtype.ext h)
  rcases Seymour.irreducible_cases _ hCtu hirr with h1 | h2 | ⟨I, J, hs1, hs2, hr⟩
  · left
    rcases h1 with h | h
    · exact Or.inl (Seymour.network_extend S hS c hc.1 eI eJ h)
    · refine Or.inr (Seymour.network_extend S.transpose hS.transpose (c.2, c.1)
        (delReachable_transpose S c hc.1) eJ eI ?_)
      exact h
  · right; left
    rcases h2 with h | h
    · exact Or.inl (reducesTo_of_core S c hc.1 eI eJ hirr _ h)
    · exact Or.inr (reducesTo_of_core S c hc.1 eI eJ hirr _ h)
  · right; right
    rcases split_cases _ hCtu hirr I J hs1 hs2 hr with ⟨d, hk, hd⟩ | ⟨p, q, hpq, d, hk, hd⟩
    · obtain ⟨d', _, hd'⟩ := Seymour.decomp_extend S hS c hc.1 eI eJ d hd
      exact Or.inl ⟨d', hd'⟩
    · right
      have hne : S (eI p).1 (eJ q).1 ≠ 0 := hpq
      obtain ⟨hMtu, hMcore⟩ := Seymour.pivot_core S hS (eI p).1 (eJ q).1 hne
      have hMc := hMcore c (eI p).2 (eJ q).2 hc
      have hsub := pivot_submatrix S (fun a => (eI a).1) (fun b => (eJ b).1) hinjI hinjJ p q
      obtain ⟨d', hk', hd'⟩ := Seymour.decomp_extend (pivot S (eI p).1 (eJ q).1) hMtu c hMc.1
        eI eJ d (by rw [hsub]; exact hd)
      exact ⟨(eI p).1, (eJ q).1, hne, d', by rw [hk']; exact hk, hd'⟩


end SK
end CongruencyTU

open CongruencyTU

theorem solution :
    ∀ {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ), T.IsTotallyUnimodular →
      SeymourCase1 T.transpose ∨ SeymourCase2 T.transpose ∨
        SeymourCase3 T.transpose ∨ SeymourCase4 T.transpose :=
  fun T hT => SK.main T.transpose hT.transpose
