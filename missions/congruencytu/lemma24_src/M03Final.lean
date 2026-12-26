import Ram.M03Poly

open Matrix CongruencyTU CongruencyTU.M03
set_option autoImplicit false
namespace CongruencyTURam.M03P

/-- The host needs only a feasible point or a maximum of a specified row.
The solver receives no feasible witness. A row objective is bounded by its own RHS. -/
def RowSolver : Prop :=
  ∃ (P : Program) (p q : Polynomial ℕ), ∀ (k n : ℕ) (T : Matrix (Fin k) (Fin n) ℤ)
    (b : Fin k → ℤ) (c : Fin n → ℤ), T.IsTotallyUnimodular →
    (∃ z, T *ᵥ z ≤ b) → (c = 0 ∨ ∃ i, T i = -c) →
    let J := [(k : ℤ), (n : ℤ)] ++ encMat T ++ encVec b ++ encVec c
    DetRunOK P J p q ∧ ∃ x, T *ᵥ x ≤ b ∧ (∀ z, T *ᵥ z ≤ b → c ⬝ᵥ x ≤ c ⬝ᵥ z) ∧
      ∃ tail, detOut P J p = 2 :: (encVec x ++ tail)

theorem cert_to_row (lp : LPSpec) : RowSolver := by
  obtain ⟨P,p,q,solver⟩ := lp
  refine ⟨P,p,q,?_⟩
  rintro k n T b c ht ⟨z,hz⟩ hc
  obtain ⟨run,cert⟩ := solver k n T b c ht
  refine ⟨run,?_⟩
  rcases cert with ⟨a,ha,he,hb,_⟩ | ⟨_,v,_,hv,hneg,_⟩ | ⟨x,a,hx,ha,he,eq,out⟩
  · exact (farkas_absurd ha he hb hz).elim
  · rcases hc with rfl | ⟨i,hi⟩
    · simp at hneg
    · have h : T i ⬝ᵥ v ≤ 0 := hv i
      rw [hi,neg_dotProduct] at h
      omega
  · refine ⟨x,hx,?_,_,out⟩
    intro w hw
    have := weak_duality ha he hw
    rwa [eq,neg_neg] at this

theorem lemma_25_of_row (h8 : CompressionSpec) (h7 : DecompositionSpec) (lp : RowSolver) :
    ∃ (P : Program) (p q : Polynomial ℕ), ∀ (Q : RInst) (d : Fin Q.n → ℤ),
      Q.Valid → Q.Feasible → IsTUAppendable Q.T d →
      DetRunOK P (Q.enc ++ encVec d) p q ∧
      ∃ ℓ u : ℤ, detOut P (Q.enc ++ encVec d) p = [ℓ, u] ∧
        u - ℓ ≤ (Q.m : ℤ) - Q.R.card ∧
        (Q.Feasible ↔ ∃ x, Q.IsSol x ∧ ℓ ≤ d ⬝ᵥ x ∧ d ⬝ᵥ x ≤ u) := by
  obtain ⟨P,p,q,solver⟩ := lp
  refine ⟨(main P).prog,timePoly P p,bitPoly P q,?_⟩
  intro Q d hQ hf hd
  obtain ⟨z,hz,_⟩ := hf
  obtain ⟨h1,x,hx,_,o1⟩ := solver Q.k Q.n Q.T Q.b 0 hQ.1 ⟨z,hz⟩ (.inl rfl)
  let β := width Q - d ⬝ᵥ x
  have hn : 0 ≤ width Q := by rw [width_nat Q hQ]; positivity
  have feasible : cutMat Q.T d *ᵥ x ≤ cutRhs Q.b β :=
    (cut_le_iff _ _ _ _ _).mpr ⟨hx,by unfold β; omega⟩
  have last : cutMat Q.T d (Fin.last Q.k) = -d := by ext i; simp [cutMat]
  obtain ⟨h2,y,hy,hmin,o2⟩ := solver (Q.k+1) Q.n (cutMat Q.T d) (cutRhs Q.b β)
    d (cutMat_tu hd) ⟨x,feasible⟩ (.inr ⟨_,last⟩)
  have he : Q.Feasible ↔ ∃ w, Q.IsSol w ∧ d ⬝ᵥ y ≤ d ⬝ᵥ w ∧ d ⬝ᵥ w ≤ d ⬝ᵥ y + width Q := by
    unfold β at hy hmin
    rw [width_nat Q hQ] at hy hmin ⊢
    exact lemma25_core h8 h7 Q hQ hd x y hx hy hmin
  have hw : (d ⬝ᵥ y + width Q) - d ⬝ᵥ y ≤ (Q.m : ℤ) - Q.R.card := by unfold width; omega
  change DetRunOK P (J₁ Q) p q at h1
  change DetRunOK P (J₂ Q d (width Q - d ⬝ᵥ x)) p q at h2
  let I := input Q d
  let s := (fullScale P q).eval (bitSize I)
  obtain ⟨hs,hm,hq1,hq2⟩ := scales (d := d) h1 o1
  have bx : ∀ i, |x i| ≤ (2 : ℤ)^s := fun i =>
    (out_bound h1 o1 i).trans (pow_le_pow_right₀ (by decide) hq1)
  have by' : ∀ i, |y i| ≤ (2 : ℤ)^s := fun i =>
    (out_bound h2 o2 i).trans (pow_le_pow_right₀ (by decide) hq2)
  have hB := big_budget hs
  have e1 := enough_budget hs (b := (layout Q).b1) (by unfold Lay.top Lay.b2; omega) hm hq1
  have e2 := enough_budget hs (b := (layout Q).b2) (by unfold Lay.top; omega) hm hq2
  obtain ⟨dx,cut⟩ := scalar_dot hs bx
  have dy := (scalar_dot hs by').1
  obtain ⟨r,k,exec,hk,r0,r1,r2⟩ := main_ok hB h1 h2 o1 o2 e1 e2 dx dy cut
  have initial : Fits (budget s).Bb (initState I).reg := by
    apply (init_fits I).mono
    apply le_trans _ (budget s).n₀_le
    change bitSize I ≤ s at hs
    change bitSize I + 1 ≤ expN s + 1
    unfold expN; omega
  have ok := detRun_of_exec (p := timePoly P p) (q := bitPoly P q) exec initial
    (hk.trans (time_ok P p Q d x)) (fun _ hr j => by rw [bits_ok]; exact Nat.size_le.mpr (hr j))
  refine ⟨ok.1,d ⬝ᵥ y,d ⬝ᵥ y + width Q,ok.2.trans ?_,hw,he⟩
  rw [r0]
  change [r 1,r 2] = _
  rw [r1,r2]

theorem lemma_25_of_lp (h8 : CompressionSpec) (h7 : DecompositionSpec) (lp : LPSpec) :
    ∃ (P : Program) (p q : Polynomial ℕ), ∀ (Q : RInst) (d : Fin Q.n → ℤ),
      Q.Valid → Q.Feasible → IsTUAppendable Q.T d →
      DetRunOK P (Q.enc ++ encVec d) p q ∧
      ∃ ℓ u : ℤ, detOut P (Q.enc ++ encVec d) p = [ℓ, u] ∧
        u - ℓ ≤ (Q.m : ℤ) - Q.R.card ∧
        (Q.Feasible ↔ ∃ x, Q.IsSol x ∧ ℓ ≤ d ⬝ᵥ x ∧ d ⬝ᵥ x ≤ u) :=
  lemma_25_of_row h8 h7 (cert_to_row lp)

end CongruencyTURam.M03P
