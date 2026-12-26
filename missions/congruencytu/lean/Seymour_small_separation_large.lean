import Mathlib
import Definitions.Def_CongruencyTU_PivotMinor
import Definitions.Def_CongruencyTU_Core

namespace CongruencyTU
namespace SmallSep

open Matrix

variable {k n : ℕ}

/-- No redundant row or column. -/
structure Irr (C : Matrix (Fin k) (Fin n) ℤ) : Prop where
  row : ∀ i, 2 ≤ (Finset.univ.filter fun j => C i j ≠ 0).card
  col : ∀ j, 2 ≤ (Finset.univ.filter fun i => C i j ≠ 0).card
  rows : ∀ i i', i' ≠ i → ∀ s : ℤ, s = 1 ∨ s = -1 → ∃ j, C i' j ≠ s * C i j
  cols : ∀ j j', j' ≠ j → ∀ s : ℤ, s = 1 ∨ s = -1 → ∃ i, C i j' ≠ s * C i j

theorem Irr.of_noStep {C : Matrix (Fin k) (Fin n) ℤ}
    (h : ∀ c', ¬ DelStep C (Finset.univ, Finset.univ) c') : Irr C := by
  refine ⟨fun i => ?_, fun j => ?_, fun i i' hne s hs => ?_, fun j j' hne s hs => ?_⟩
  · by_contra hc
    exact h _ (DelStep.rowSparse _ _ i (Finset.mem_univ _) (by omega))
  · by_contra hc
    exact h _ (DelStep.colSparse _ _ j (Finset.mem_univ _) (by omega))
  · by_contra hc
    push Not at hc
    refine h _ (DelStep.rowRepeat _ _ i i' (Finset.mem_univ _) (Finset.mem_univ _) hne ?_)
    rcases hs with rfl | rfl
    · exact Or.inl fun j _ => by simpa using hc j
    · exact Or.inr fun j _ => by simpa using hc j
  · by_contra hc
    push Not at hc
    refine h _ (DelStep.colRepeat _ _ j j' (Finset.mem_univ _) (Finset.mem_univ _) hne ?_)
    rcases hs with rfl | rfl
    · exact Or.inl fun i _ => by simpa using hc i
    · exact Or.inr fun i _ => by simpa using hc i

theorem Irr.transpose {C : Matrix (Fin k) (Fin n) ℤ} (h : Irr C) : Irr C.transpose :=
  ⟨h.col, h.row, h.cols, h.rows⟩

/-- What a separation of connectivity at most one says about the entries. -/
structure Thin (C : Matrix (Fin k) (Fin n) ℤ) (I : Finset (Fin k)) (J : Finset (Fin n)) : Prop where
  inside : ∀ i i' l m, i ∈ I → i' ∈ I → l ∉ J → m ∉ J → C i l * C i' m = C i m * C i' l
  outside : ∀ i i' l m, i ∉ I → i' ∉ I → l ∈ J → m ∈ J → C i l * C i' m = C i m * C i' l
  cross : ∀ i l i' m, i ∈ I → l ∉ J → i' ∉ I → m ∈ J → C i l = 0 ∨ C i' m = 0

theorem Thin.compl {C : Matrix (Fin k) (Fin n) ℤ} {I J} (h : Thin C I J) : Thin C Iᶜ Jᶜ := by
  refine ⟨fun i i' l m hi hi' hl hm => ?_, fun i i' l m hi hi' hl hm => ?_,
    fun i l i' m hi hl hi' hm => ?_⟩
  · exact h.outside i i' l m (by simpa using hi) (by simpa using hi') (by simpa using hl)
      (by simpa using hm)
  · exact h.inside i i' l m (by simpa using hi) (by simpa using hi') (by simpa using hl)
      (by simpa using hm)
  · exact (h.cross i' m i l (by simpa using hi') (by simpa using hm) (by simpa using hi)
      (by simpa using hl)).symm

theorem Thin.transpose {C : Matrix (Fin k) (Fin n) ℤ} {I J} (h : Thin C I J) :
    Thin C.transpose J I := by
  refine ⟨fun j j' l m hj hj' hl hm => ?_, fun j j' l m hj hj' hl hm => ?_,
    fun j l j' m hj hl hj' hm => ?_⟩
  · simp only [transpose_apply]
    rw [h.outside l m j j' hl hm hj hj', mul_comm]
  · simp only [transpose_apply]
    rw [h.inside l m j j' hl hm hj hj', mul_comm]
  · exact (h.cross m j' l j hm hj' hl hj).symm

/-- A non-zero `2 × 2` minor forces rank at least two. -/
theorem two_le_rank {α β : Type} [Fintype α] [Fintype β] (M : Matrix α β ℤ) (i i' : α) (l m : β)
    (h : M i l * M i' m ≠ M i m * M i' l) : 2 ≤ (M.map (Int.cast : ℤ → ℚ)).rank := by
  have hu : IsUnit ((M.map (Int.cast : ℤ → ℚ)).submatrix ![i, i'] ![l, m]) := by
    rw [isUnit_iff_isUnit_det, det_fin_two, isUnit_iff_ne_zero, sub_ne_zero]
    simp only [submatrix_apply, map_apply, cons_val_zero, cons_val_one]
    exact_mod_cast h
  have h2 := rank_of_isUnit _ hu
  have h3 := rank_submatrix_le (M.map (Int.cast : ℤ → ℚ)) ![i, i'] ![l, m]
  simp only [Fintype.card_fin] at h2
  omega

theorem one_le_rank {α β : Type} [Fintype α] [Fintype β] (M : Matrix α β ℤ) (i : α) (l : β)
    (h : M i l ≠ 0) : 1 ≤ (M.map (Int.cast : ℤ → ℚ)).rank := by
  have hu : IsUnit ((M.map (Int.cast : ℤ → ℚ)).submatrix ![i] ![l]) := by
    rw [isUnit_iff_isUnit_det, det_fin_one, isUnit_iff_ne_zero]
    simp only [submatrix_apply, map_apply, cons_val_zero]
    exact_mod_cast h
  have h2 := rank_of_isUnit _ hu
  have h3 := rank_submatrix_le (M.map (Int.cast : ℤ → ℚ)) ![i] ![l]
  simp only [Fintype.card_fin] at h2
  omega

theorem Thin.of_le {C : Matrix (Fin k) (Fin n) ℤ} {I J} (h : connectivity C I J ≤ 1) :
    Thin C I J := by
  unfold connectivity at h
  refine ⟨fun i i' l m hi hi' hl hm => ?_, fun i i' l m hi hi' hl hm => ?_,
    fun i l i' m hi hl hi' hm => ?_⟩
  · by_contra hc
    have := two_le_rank (C.submatrix (fun i : {i // i ∈ I} => i.1) (fun j : {j // j ∉ J} => j.1))
      ⟨i, hi⟩ ⟨i', hi'⟩ ⟨l, hl⟩ ⟨m, hm⟩ hc
    omega
  · by_contra hc
    have := two_le_rank (C.submatrix (fun i : {i // i ∉ I} => i.1) (fun j : {j // j ∈ J} => j.1))
      ⟨i, hi⟩ ⟨i', hi'⟩ ⟨l, hl⟩ ⟨m, hm⟩ hc
    omega
  · by_contra hc
    push Not at hc
    have h1 := one_le_rank (C.submatrix (fun i : {i // i ∈ I} => i.1) (fun j : {j // j ∉ J} => j.1))
      ⟨i, hi⟩ ⟨l, hl⟩ hc.1
    have h2 := one_le_rank (C.submatrix (fun i : {i // i ∉ I} => i.1) (fun j : {j // j ∈ J} => j.1))
      ⟨i', hi'⟩ ⟨m, hm⟩ hc.2
    omega

theorem sign_of_tu {C : Matrix (Fin k) (Fin n) ℤ} (hC : C.IsTotallyUnimodular) {i j}
    (h : C i j ≠ 0) : C i j = 1 ∨ C i j = -1 := by
  obtain ⟨s, hs⟩ := hC.apply i j
  cases s <;> simp at hs
  · exact absurd hs.symm h
  · exact Or.inr hs.symm
  · exact Or.inl hs.symm

/-- A row has a non-zero entry outside a given column. -/
theorem Irr.exists_ne {C : Matrix (Fin k) (Fin n) ℤ} (h : Irr C) (i : Fin k) (j : Fin n) :
    ∃ l, l ≠ j ∧ C i l ≠ 0 := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (h.row i)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  by_cases haj : a = j
  · exact ⟨b, fun hbj => hab (haj.trans hbj.symm), hb⟩
  · exact ⟨a, haj, ha⟩

/-- Two rows which are dependent off the column set `J` agree up to sign there. -/
theorem prop_rows {C : Matrix (Fin k) (Fin n) ℤ} (hC : C.IsTotallyUnimodular)
    (J : Finset (Fin n)) (i i' : Fin k)
    (hdep : ∀ l m, l ∉ J → m ∉ J → C i l * C i' m = C i m * C i' l)
    (l : Fin n) (hl : l ∉ J) (hil : C i l ≠ 0)
    (m₀ : Fin n) (hm₀ : m₀ ∉ J) (hm₀' : C i' m₀ ≠ 0) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ m, m ∉ J → C i' m = s * C i m := by
  have hi'l : C i' l ≠ 0 := by
    intro h0
    have := hdep l m₀ hl hm₀
    rw [h0, mul_zero] at this
    exact (mul_ne_zero hil hm₀') this
  rcases sign_of_tu hC hil with a | a <;> rcases sign_of_tu hC hi'l with b | b
  · refine ⟨1, Or.inl rfl, fun m hm => ?_⟩
    have := hdep l m hl hm; rw [a, b] at this; omega
  · refine ⟨-1, Or.inr rfl, fun m hm => ?_⟩
    have := hdep l m hl hm; rw [a, b] at this; omega
  · refine ⟨-1, Or.inr rfl, fun m hm => ?_⟩
    have := hdep l m hl hm; rw [a, b] at this; omega
  · refine ⟨1, Or.inl rfl, fun m hm => ?_⟩
    have := hdep l m hl hm; rw [a, b] at this; omega

theorem no_rows {C : Matrix (Fin k) (Fin n) ℤ} (hC : C.IsTotallyUnimodular) (hI : Irr C)
    {I : Finset (Fin k)} (h : Thin C I ∅) : ¬ 1 < I.card := by
  intro hc
  obtain ⟨i, hi, i', hi', hne⟩ := Finset.one_lt_card.1 hc
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by have := hI.row i; omega :
    0 < (Finset.univ.filter fun j => C i j ≠ 0).card)
  obtain ⟨b, hb⟩ := Finset.card_pos.1 (by have := hI.row i'; omega :
    0 < (Finset.univ.filter fun j => C i' j ≠ 0).card)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  obtain ⟨s, hs, hrow⟩ := prop_rows hC ∅ i i'
    (fun l m hl hm => h.inside i i' l m hi hi' hl hm) a (by simp) ha b (by simp) hb
  obtain ⟨j, hj⟩ := hI.rows i i' hne.symm s hs
  exact hj (hrow j (by simp))

theorem no_one_one {C : Matrix (Fin k) (Fin n) ℤ} (hI : Irr C) {i : Fin k} {j : Fin n}
    (h : Thin C {i} {j}) : False := by
  obtain ⟨l, hlj, hil⟩ := hI.exists_ne i j
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (hI.col j)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  have key : ∀ i', C i' j ≠ 0 → i' = i := by
    intro i' hi'
    by_contra hne
    rcases h.cross i l i' j (by simp) (by simpa using hlj) (by simpa using hne) (by simp) with h0 | h0
    exacts [hil h0, hi' h0]
  exact hab ((key a ha).trans (key b hb).symm)

theorem no_two_one {C : Matrix (Fin k) (Fin n) ℤ} (hC : C.IsTotallyUnimodular) (hI : Irr C)
    {i i' : Fin k} (hne : i ≠ i') {j : Fin n} (h : Thin C {i, i'} {j}) : False := by
  obtain ⟨l, hlj, hil⟩ := hI.exists_ne i j
  obtain ⟨m, hmj, hi'm⟩ := hI.exists_ne i' j
  have supp : ∀ x, C x j ≠ 0 → x = i ∨ x = i' := by
    intro x hx
    by_contra hc
    rcases h.cross i l x j (by simp) (by simpa using hlj) (by simpa using hc) (by simp) with h0 | h0
    exacts [hil h0, hx h0]
  have both : C i j ≠ 0 ∧ C i' j ≠ 0 := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (hI.col j)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rcases supp a ha with rfl | rfl <;> rcases supp b hb with rfl | rfl
    exacts [absurd rfl hab, ⟨ha, hb⟩, ⟨hb, ha⟩, absurd rfl hab]
  obtain ⟨s, hs, hrow⟩ := prop_rows hC {j} i i'
    (fun a b ha hb => h.inside i i' a b (by simp) (by simp) ha hb)
    l (by simpa using hlj) hil m (by simpa using hmj) hi'm
  have hj : C i' j = s * C i j := by
    by_contra hbad
    have h2 := (isTotallyUnimodular_iff C).1 hC 2 ![i, i'] ![j, l]
    rw [det_fin_two] at h2
    simp only [submatrix_apply, cons_val_zero, cons_val_one] at h2
    have hl := hrow l (by simpa using hlj)
    have e : C i' j = -(s * C i j) := by
      rcases hs with rfl | rfl <;> rcases sign_of_tu hC both.1 with a | a <;>
        rcases sign_of_tu hC both.2 with b | b <;> omega
    rw [hl, e] at h2
    obtain ⟨t, ht⟩ := h2
    rcases hs with rfl | rfl <;> rcases sign_of_tu hC both.1 with a | a <;>
      rcases sign_of_tu hC hil with b | b <;> rw [a, b] at ht <;> cases t <;> simp at ht
  obtain ⟨x, hx⟩ := hI.rows i i' hne.symm s hs
  by_cases hxj : x = j
  · subst hxj; exact hx hj
  · exact hx (hrow x (by simpa using hxj))

theorem not_small {C : Matrix (Fin k) (Fin n) ℤ} (hC : C.IsTotallyUnimodular) (hI : Irr C)
    {I : Finset (Fin k)} {J : Finset (Fin n)} (h : Thin C I J)
    (h2 : 2 ≤ I.card + J.card) : 4 ≤ I.card + J.card := by
  by_contra hc
  have cases : (J.card = 0 ∧ 1 < I.card) ∨ (I.card = 0 ∧ 1 < J.card) ∨
      (I.card = 1 ∧ J.card = 1) ∨ (I.card = 2 ∧ J.card = 1) ∨ (I.card = 1 ∧ J.card = 2) := by
    omega
  rcases cases with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · rw [Finset.card_eq_zero] at a; subst a
    exact no_rows hC hI h b
  · rw [Finset.card_eq_zero] at a; subst a
    exact no_rows hC.transpose hI.transpose h.transpose b
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 a
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 b
    exact no_one_one hI h
  · obtain ⟨i, i', hne, rfl⟩ := Finset.card_eq_two.1 a
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 b
    exact no_two_one hC hI hne h
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 a
    obtain ⟨j, j', hne, rfl⟩ := Finset.card_eq_two.1 b
    exact no_two_one hC.transpose hI.transpose hne h.transpose

end SmallSep
end CongruencyTU

open CongruencyTU

theorem solution :
    ∀ {k n : ℕ} (C : Matrix (Fin k) (Fin n) ℤ), C.IsTotallyUnimodular →
      (∀ c', ¬ DelStep C (Finset.univ, Finset.univ) c') →
      ∀ (I : Finset (Fin k)) (J : Finset (Fin n)),
        2 ≤ I.card + J.card → 2 ≤ Iᶜ.card + Jᶜ.card → connectivity C I J ≤ 1 →
        4 ≤ I.card + J.card ∧ 4 ≤ Iᶜ.card + Jᶜ.card := by
  intro k n C hC hirr I J h1 h2 h3
  have hI := SmallSep.Irr.of_noStep hirr
  have ht := SmallSep.Thin.of_le h3
  exact ⟨SmallSep.not_small hC hI ht h1, SmallSep.not_small hC hI ht.compl h2⟩
