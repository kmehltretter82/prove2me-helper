import Mathlib
import Definitions.Def_CongruencyTU_NetworkCCC
import Theorems.Thm_CongruencyTU_Network_tree_potential

open Matrix

namespace CongruencyTU.NetCCC.C37

open CongruencyTU CongruencyTU.NetCCC

/-- Flow conservation is the vanishing of `Σ_a f(a) (p(tail a) − p(head a))` for every potential `p`. -/
theorem circ_iff_potential (G : CircNet) (f : Fin G.na → ℤ) :
    (∀ v : Fin G.nv, ∑ a ∈ Finset.univ.filter (fun a => (G.arc a).1 = v), f a =
      ∑ a ∈ Finset.univ.filter (fun a => (G.arc a).2 = v), f a) ↔
    ∀ p : Fin G.nv → ℤ, ∑ a, f a * (p (G.arc a).1 - p (G.arc a).2) = 0 := by
  constructor
  · intro h p
    have h1 : ∑ a, f a * p (G.arc a).1 =
        ∑ v, p v * ∑ a ∈ Finset.univ.filter (fun a => (G.arc a).1 = v), f a := by
      rw [← Finset.sum_fiberwise Finset.univ (fun a => (G.arc a).1)
        (fun a => f a * p (G.arc a).1)]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [(Finset.mem_filter.1 ha).2, mul_comm]
    have h2 : ∑ a, f a * p (G.arc a).2 =
        ∑ v, p v * ∑ a ∈ Finset.univ.filter (fun a => (G.arc a).2 = v), f a := by
      rw [← Finset.sum_fiberwise Finset.univ (fun a => (G.arc a).2)
        (fun a => f a * p (G.arc a).2)]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [(Finset.mem_filter.1 ha).2, mul_comm]
    simp only [mul_sub, Finset.sum_sub_distrib, h1, h2]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun v _ => by rw [h v, sub_self]
  · intro h v
    have := h (fun w => if w = v then 1 else 0)
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero] at this
    rw [Finset.sum_filter, Finset.sum_filter]
    linarith

variable {k n : ℕ}

/-- Splitting a sum over the arcs `U, Ū, Ē, E` of `cccOf`. -/
theorem sum_split (F : Fin (k + k + n + n) → ℤ) :
    ∑ a, F a = ∑ u : Fin k, F (Fin.castAdd n (Fin.castAdd n (Fin.castAdd k u))) +
      ∑ u : Fin k, F (Fin.castAdd n (Fin.castAdd n (Fin.natAdd k u))) +
      ∑ e : Fin n, F (Fin.castAdd n (Fin.natAdd (k + k) e)) +
      ∑ e : Fin n, F (Fin.natAdd (k + k + n) e) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_add]

section

variable (tree : Fin k → Fin (k + 1) × Fin (k + 1)) (arc : Fin n → Fin (k + 1) × Fin (k + 1))
  (b' : Fin k → ℤ) (c γ : Fin n → ℤ) (m : ℕ) (r : ℤ)

theorem len_dot (f : Fin (k + k + n + n) → ℤ) :
    (cccOf tree arc b' c γ m r).len ⬝ᵥ f = c ⬝ᵥ cccToX f := by
  show ∑ i : Fin (k + k + n + n), (cccOf tree arc b' c γ m r).len i * f i = _
  rw [sum_split]
  simp only [cccOf, Fin.append_left, Fin.append_right, zero_mul, Finset.sum_const_zero,
    zero_add, neg_mul, Finset.sum_neg_distrib]
  simp only [dotProduct, cccToX, mul_sub, Finset.sum_sub_distrib]
  ring

theorem eta_dot (f : Fin (k + k + n + n) → ℤ) :
    (cccOf tree arc b' c γ m r).η ⬝ᵥ f = γ ⬝ᵥ cccToX f := by
  show ∑ i : Fin (k + k + n + n), (cccOf tree arc b' c γ m r).η i * f i = _
  rw [sum_split]
  simp only [cccOf, Fin.append_left, Fin.append_right, zero_mul, Finset.sum_const_zero,
    zero_add, neg_mul, Finset.sum_neg_distrib]
  simp only [dotProduct, cccToX, mul_sub, Finset.sum_sub_distrib]
  ring

/-- The potential sum of an arbitrary flow on `cccOf`, written over the tree arcs. -/
theorem pot_sum (T : Matrix (Fin k) (Fin n) ℤ)
    (hpe : ∀ (p : Fin (k + 1) → ℤ) (e : Fin n),
      p (arc e).1 - p (arc e).2 = ∑ u, T u e * (p (tree u).1 - p (tree u).2))
    (f : Fin (k + k + n + n) → ℤ) (p : Fin (k + 1) → ℤ) :
    ∑ a, f a * (p ((cccOf tree arc b' c γ m r).arc a).1 -
        p ((cccOf tree arc b' c γ m r).arc a).2) =
      ∑ u, (f (Fin.castAdd n (Fin.castAdd n (Fin.castAdd k u))) -
          f (Fin.castAdd n (Fin.castAdd n (Fin.natAdd k u))) - (T *ᵥ cccToX f) u) *
        (p (tree u).1 - p (tree u).2) := by
  rw [sum_split]
  simp only [cccOf, Fin.append_left, Fin.append_right]
  have key : ∑ e : Fin n, f (Fin.castAdd n (Fin.natAdd (k + k) e)) * (p (arc e).2 - p (arc e).1) +
      ∑ e : Fin n, f (Fin.natAdd (k + k + n) e) * (p (arc e).1 - p (arc e).2) =
      -∑ u, (T *ᵥ cccToX f) u * (p (tree u).1 - p (tree u).2) := by
    rw [← Finset.sum_add_distrib]
    have h : ∀ e, f (Fin.castAdd n (Fin.natAdd (k + k) e)) * (p (arc e).2 - p (arc e).1) +
        f (Fin.natAdd (k + k + n) e) * (p (arc e).1 - p (arc e).2) =
        -(cccToX f e * ∑ u, T u e * (p (tree u).1 - p (tree u).2)) := by
      intro e
      rw [← hpe p e]
      simp only [cccToX]
      ring
    rw [Finset.sum_congr rfl fun e _ => h e, Finset.sum_neg_distrib]
    congr 1
    simp only [mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun e _ => by ring
  rw [add_assoc, key, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ => by ring

end

theorem max_sub_max (z : ℤ) : max z 0 - max (-z) 0 = z := by
  rcases le_total z 0 with h | h
  · rw [max_eq_right h, max_eq_left (by omega)]; ring
  · rw [max_eq_left h, max_eq_right (by omega)]; ring

theorem main {T : Matrix (Fin k) (Fin n) ℤ} {tree : Fin k → Fin (k + 1) × Fin (k + 1)}
    {arc : Fin n → Fin (k + 1) × Fin (k + 1)} (hR : Realizes T tree arc)
    (b' : Fin k → ℤ) (c γ : Fin n → ℤ) (m : ℕ) (r : ℤ) (hb : 0 ≤ b') :
    (∀ f, (cccOf tree arc b' c γ m r).IsSol f →
      T *ᵥ cccToX f ≤ b' ∧
      c ⬝ᵥ cccToX f = (cccOf tree arc b' c γ m r).len ⬝ᵥ f ∧
      γ ⬝ᵥ cccToX f ≡ r [ZMOD (m : ℤ)]) ∧
    (∀ x : Fin n → ℤ, T *ᵥ x ≤ b' →
      (∀ u, |(T *ᵥ x) u| ≤ ((m - 1 : ℕ) : ℤ)) → (∀ e, |x e| ≤ ((m - 1 : ℕ) : ℤ)) →
      γ ⬝ᵥ x ≡ r [ZMOD (m : ℤ)] →
      ∃ f, (cccOf tree arc b' c γ m r).IsSol f ∧ cccToX f = x ∧
        (cccOf tree arc b' c γ m r).len ⬝ᵥ f = c ⬝ᵥ x) := by
  obtain ⟨hT, hl, hi, hTe⟩ := hR
  have htp := Network.tree_potential k tree hT hl hi
  have hpe : ∀ (p : Fin (k + 1) → ℤ) (e : Fin n),
      p (arc e).1 - p (arc e).2 = ∑ u, T u e * (p (tree u).1 - p (tree u).2) := by
    intro p e
    simp only [hTe]
    exact (htp.1 p (arc e).1 (arc e).2).symm
  refine ⟨?_, ?_⟩
  · rintro f ⟨⟨hcap, hcons⟩, hη⟩
    have hpot := (circ_iff_potential _ f).1 hcons
    have hrow : ∀ u0, (T *ᵥ cccToX f) u0 =
        f (Fin.castAdd n (Fin.castAdd n (Fin.castAdd k u0))) -
          f (Fin.castAdd n (Fin.castAdd n (Fin.natAdd k u0))) := by
      intro u0
      obtain ⟨p, -, hp⟩ := htp.2 (Pi.single u0 1)
      have h0 : ∑ u, (f (Fin.castAdd n (Fin.castAdd n (Fin.castAdd k u))) -
          f (Fin.castAdd n (Fin.castAdd n (Fin.natAdd k u))) - (T *ᵥ cccToX f) u) *
            (p (tree u).1 - p (tree u).2) = 0 := by
        rw [← pot_sum tree arc b' c γ m r T hpe f p]
        exact hpot p
      simp only [← hp, mul_ite, mul_one, mul_zero, Pi.single_apply] at h0
      rw [Finset.sum_ite_eq'] at h0
      simp only [Finset.mem_univ, if_true] at h0
      linarith
    refine ⟨fun u0 => ?_, (len_dot tree arc b' c γ m r f).symm, ?_⟩
    · rw [hrow u0]
      have h1 := (hcap (Fin.castAdd n (Fin.castAdd n (Fin.castAdd k u0)))).2
      have h2 := (hcap (Fin.castAdd n (Fin.castAdd n (Fin.natAdd k u0)))).1
      change f _ ≤ ((Fin.append (Fin.append (Fin.append (fun u => min (b' u).toNat (m - 1))
        (fun _ => m - 1)) (fun _ => m - 1)) (fun _ => m - 1) _ : ℕ) : ℤ) at h1
      simp only [Fin.append_left] at h1
      have h3 : ((min (b' u0).toNat (m - 1) : ℕ) : ℤ) ≤ b' u0 := by
        have := hb u0
        have : ((b' u0).toNat : ℤ) = b' u0 := Int.toNat_of_nonneg this
        omega
      linarith
    · rw [← eta_dot tree arc b' c γ m r f]
      exact hη
  · intro x hTx hrowb hcolb hγ
    let f : Fin (k + k + n + n) → ℤ :=
      Fin.append (Fin.append (Fin.append (fun u => max ((T *ᵥ x) u) 0)
        (fun u => max (-(T *ᵥ x) u) 0)) (fun e => max (x e) 0)) (fun e => max (-x e) 0)
    have hfx : cccToX f = x := by
      funext e
      simp only [cccToX, f, Fin.append_left, Fin.append_right]
      exact max_sub_max (x e)
    refine ⟨f, ⟨⟨fun a => ?_, ?_⟩, ?_⟩, hfx, by rw [len_dot, hfx]⟩
    · refine Fin.addCases (fun a => ?_) (fun e => ?_) a
      · refine Fin.addCases (fun a => ?_) (fun e => ?_) a
        · refine Fin.addCases (fun u => ?_) (fun u => ?_) a
          · simp only [f, Fin.append_left]
            change 0 ≤ max ((T *ᵥ x) u) 0 ∧ max ((T *ᵥ x) u) 0 ≤
              ((Fin.append (Fin.append (Fin.append (fun u => min (b' u).toNat (m - 1))
                (fun _ => m - 1)) (fun _ => m - 1)) (fun _ => m - 1)
                (Fin.castAdd n (Fin.castAdd n (Fin.castAdd k u))) : ℕ) : ℤ)
            simp only [Fin.append_left]
            have h1 := hTx u
            have h2 := (abs_le.1 (hrowb u)).2
            have h3 : ((b' u).toNat : ℤ) = b' u := Int.toNat_of_nonneg (hb u)
            refine ⟨le_max_right _ _, ?_⟩
            rw [Nat.cast_min, h3]
            exact max_le (le_min h1 h2) (le_min (hb u) (by positivity))
          · simp only [f, Fin.append_left, Fin.append_right]
            change 0 ≤ max (-(T *ᵥ x) u) 0 ∧ max (-(T *ᵥ x) u) 0 ≤
              ((Fin.append (Fin.append (Fin.append (fun u => min (b' u).toNat (m - 1))
                (fun _ => m - 1)) (fun _ => m - 1)) (fun _ => m - 1)
                (Fin.castAdd n (Fin.castAdd n (Fin.natAdd k u))) : ℕ) : ℤ)
            simp only [Fin.append_left, Fin.append_right]
            have h2 := (abs_le.1 (hrowb u)).1
            exact ⟨le_max_right _ _, max_le (by linarith) (by positivity)⟩
        · simp only [f, Fin.append_left, Fin.append_right]
          change 0 ≤ max (x e) 0 ∧ max (x e) 0 ≤
            ((Fin.append (Fin.append (Fin.append (fun u => min (b' u).toNat (m - 1))
              (fun _ => m - 1)) (fun _ => m - 1)) (fun _ => m - 1)
              (Fin.castAdd n (Fin.natAdd (k + k) e)) : ℕ) : ℤ)
          simp only [Fin.append_left, Fin.append_right]
          have h2 := (abs_le.1 (hcolb e)).2
          exact ⟨le_max_right _ _, max_le h2 (by positivity)⟩
      · simp only [f, Fin.append_right]
        change 0 ≤ max (-x e) 0 ∧ max (-x e) 0 ≤
          ((Fin.append (Fin.append (Fin.append (fun u => min (b' u).toNat (m - 1))
            (fun _ => m - 1)) (fun _ => m - 1)) (fun _ => m - 1)
            (Fin.natAdd (k + k + n) e) : ℕ) : ℤ)
        simp only [Fin.append_right]
        have h2 := (abs_le.1 (hcolb e)).1
        exact ⟨le_max_right _ _, max_le (by linarith) (by positivity)⟩
    · refine (circ_iff_potential (cccOf tree arc b' c γ m r).toCircNet f).2 fun p => ?_
      refine (pot_sum tree arc b' c γ m r T hpe f p).trans ?_
      rw [hfx]
      refine Finset.sum_eq_zero fun u _ => ?_
      simp only [f, Fin.append_left, Fin.append_right, max_sub_max, sub_self, zero_mul]
    · change (cccOf tree arc b' c γ m r).η ⬝ᵥ f ≡ r [ZMOD (m : ℤ)]
      rw [eta_dot, hfx]
      exact hγ

end CongruencyTU.NetCCC.C37

open CongruencyTU

theorem solution :
    ∀ {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ) (tree : Fin k → Fin (k + 1) × Fin (k + 1))
      (arc : Fin n → Fin (k + 1) × Fin (k + 1)), NetCCC.Realizes T tree arc →
      ∀ (b' : Fin k → ℤ) (c γ : Fin n → ℤ) (m : ℕ) (r : ℤ), 0 ≤ b' →
        (∀ f, (NetCCC.cccOf tree arc b' c γ m r).IsSol f →
          T *ᵥ NetCCC.cccToX f ≤ b' ∧
          c ⬝ᵥ NetCCC.cccToX f = (NetCCC.cccOf tree arc b' c γ m r).len ⬝ᵥ f ∧
          γ ⬝ᵥ NetCCC.cccToX f ≡ r [ZMOD (m : ℤ)]) ∧
        (∀ x : Fin n → ℤ, T *ᵥ x ≤ b' →
          (∀ u, |(T *ᵥ x) u| ≤ ((m - 1 : ℕ) : ℤ)) → (∀ e, |x e| ≤ ((m - 1 : ℕ) : ℤ)) →
          γ ⬝ᵥ x ≡ r [ZMOD (m : ℤ)] →
          ∃ f, (NetCCC.cccOf tree arc b' c γ m r).IsSol f ∧ NetCCC.cccToX f = x ∧
            (NetCCC.cccOf tree arc b' c γ m r).len ⬝ᵥ f = c ⬝ᵥ x) :=
  fun _ _ _ hR b' c γ m r hb => NetCCC.C37.main hR b' c γ m r hb
