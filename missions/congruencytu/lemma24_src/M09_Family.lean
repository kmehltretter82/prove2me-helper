import Proofs.M09_HexPoints
import Proofs.M05_Sides

/-! # M09 (theorem_22), step 4: residue arithmetic, Cauchy–Davenport, and `fam₁`/`fam₂`

Pure mathematics for the decision and family construction of Theorem 22 (assuming WLOG `nB ≤ nA`
after `swapForm`):
* `diffRes m R S`: target residue set `R - S (mod m)`; elementary Cauchy–Davenport proof
  `diffRes_card_gt` showing `|R| + 1 ≤ |R - S|` when `m` is prime, `0 < |R| < m`, `|S| ≥ 2`.
* `shiftRes m R r₀`: shifted residue set `R - r₀ (mod m)` with `|shiftRes m R r₀| = |R|`.
* `fam2Inst F p S`: A-problem at point `p` with target `R - S`, valid TU `RInst` on `F.nA` vars.
* `fam1Inst F ℓ' u' r₀ r₁ r₂`: reduced A-problem on `F.nA + 1` vars (`M05.sideMat F.A F.e F.h`),
  valid TU `RInst` with `|R'| = |R|`, sound for ANY verified linear sub-pattern, complete for
  covered solutions.
* `many_residues_hit_nat`: if `|S| = m - |R| + 1` and `S ⊆ range m`, any `a : ℤ` hits `R` with
  some `s ∈ S`. -/

open Matrix CongruencyTU CongruencyTU.M05
set_option autoImplicit false

namespace CongruencyTU.M09

/-! ## Modular residue set arithmetic -/

/-- `R - S (mod m)` represented in `Finset.range m`:
`a ∈ diffRes m R S ↔ a < m ∧ ∃ s ∈ S, (a + s) % m ∈ R`. -/
def diffRes (m : ℕ) (R S : Finset ℕ) : Finset ℕ :=
  (Finset.range m).filter fun a => ∃ s ∈ S, (a + s) % m ∈ R

theorem diffRes_subset_range (m : ℕ) (R S : Finset ℕ) :
    diffRes m R S ⊆ Finset.range m :=
  Finset.filter_subset _ _

theorem inRes_iff_mod_mem {m : ℕ} (hm : 0 < m) {R : Finset ℕ} (hR : ∀ r ∈ R, r < m) (z : ℤ) :
    InRes m R z ↔ (z % (m : ℤ)).toNat ∈ R := by
  have hmZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
  have hmod0 : 0 ≤ z % (m : ℤ) := Int.emod_nonneg z (ne_of_gt hmZ)
  have hmodLt : z % (m : ℤ) < m := Int.emod_lt_of_pos z hmZ
  constructor
  · rintro ⟨r, hrR, hcon⟩
    have hlt := hR r hrR
    change z % (m : ℤ) = (r : ℤ) % (m : ℤ) at hcon
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg r) (Int.ofNat_lt.mpr hlt)] at hcon
    rw [hcon, Int.toNat_natCast]
    exact hrR
  · intro hmem
    refine ⟨(z % (m : ℤ)).toNat, hmem, ?_⟩
    change z % (m : ℤ) = (((z % (m : ℤ)).toNat : ℕ) : ℤ) % (m : ℤ)
    rw [Int.toNat_of_nonneg hmod0, Int.emod_eq_of_lt hmod0 hmodLt]

theorem inRes_diffRes_iff {m : ℕ} (hm : 0 < m) {R S : Finset ℕ}
    (hR : ∀ r ∈ R, r < m) (z : ℤ) :
    InRes m (diffRes m R S) z ↔ ∃ s ∈ S, InRes m R (z + (s : ℤ)) := by
  have hD : ∀ a ∈ diffRes m R S, a < m := fun a ha =>
    Finset.mem_range.mp (diffRes_subset_range m R S ha)
  rw [inRes_iff_mod_mem hm hD]
  have hmZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
  have hmod0 : 0 ≤ z % (m : ℤ) := Int.emod_nonneg z (ne_of_gt hmZ)
  have hmodLt : z % (m : ℤ) < m := Int.emod_lt_of_pos z hmZ
  have hnatLt : (z % (m : ℤ)).toNat < m := by omega
  simp only [diffRes, Finset.mem_filter, Finset.mem_range, hnatLt, true_and]
  constructor
  · rintro ⟨s, hsS, hmem⟩
    refine ⟨s, hsS, (inRes_iff_mod_mem hm hR _).mpr ?_⟩
    have heq : ((z + (s : ℤ)) % (m : ℤ)).toNat = ((z % (m : ℤ)).toNat + s) % m := by
      have h1 : (z + (s : ℤ)) % (m : ℤ) = ((((z % (m : ℤ)).toNat + s : ℕ) : ℤ)) % (m : ℤ) := by
        rw [Int.add_emod z (s : ℤ), Nat.cast_add, Int.toNat_of_nonneg hmod0,
            Int.add_emod (z % (m : ℤ)) (s : ℤ), Int.emod_emod]
      rw [h1, ← Int.natCast_emod, Int.toNat_natCast]
    rw [heq]; exact hmem
  · rintro ⟨s, hsS, hin⟩
    have hmem := (inRes_iff_mod_mem hm hR _).mp hin
    refine ⟨s, hsS, ?_⟩
    have heq : ((z + (s : ℤ)) % (m : ℤ)).toNat = ((z % (m : ℤ)).toNat + s) % m := by
      have h1 : (z + (s : ℤ)) % (m : ℤ) = ((((z % (m : ℤ)).toNat + s : ℕ) : ℤ)) % (m : ℤ) := by
        rw [Int.add_emod z (s : ℤ), Nat.cast_add, Int.toNat_of_nonneg hmod0,
            Int.add_emod (z % (m : ℤ)) (s : ℤ), Int.emod_emod]
      rw [h1, ← Int.natCast_emod, Int.toNat_natCast]
    rwa [← heq]

/-- Elementary Cauchy–Davenport strict growth in `ZMod m` for prime `m`:
if `0 < |R| < m` and `|S| ≥ 2`, then `|R| + 1 ≤ |diffRes m R S|`. -/
theorem diffRes_card_gt {m : ℕ} (hp : m.Prime) {R S : Finset ℕ}
    (hR : ∀ r ∈ R, r < m) (hS : ∀ s ∈ S, s < m)
    (hRne : R.Nonempty) (hRlt : R.card < m) (hS2 : 2 ≤ S.card) :
    R.card + 1 ≤ (diffRes m R S).card := by
  classical
  have : Fact m.Prime := ⟨hp⟩
  let toZ : ℕ → ZMod m := fun x => (x : ZMod m)
  have hInjOn : ∀ A : Finset ℕ, (∀ a ∈ A, a < m) → (A.image toZ).card = A.card := by
    intro A hA
    rw [Finset.card_image_iff]
    intro a ha b hb heq
    have ha' := hA a ha; have hb' := hA b hb
    have hv := congrArg ZMod.val heq
    simp only [toZ, ZMod.val_natCast, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hv
    exact hv
  let RZ : Finset (ZMod m) := R.image toZ
  let SZ : Finset (ZMod m) := S.image toZ
  let DZ : Finset (ZMod m) := (diffRes m R S).image toZ
  have hRZcard : RZ.card = R.card := hInjOn R hR
  have hSZcard : SZ.card = S.card := hInjOn S hS
  have hDZcard : DZ.card = (diffRes m R S).card :=
    hInjOn _ (fun a ha => Finset.mem_range.mp (diffRes_subset_range m R S ha))
  have hDZ_mem : ∀ x : ZMod m, x ∈ DZ ↔ ∃ y ∈ SZ, x + y ∈ RZ := by
    intro x
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      simp only [diffRes, Finset.mem_filter, Finset.mem_range] at ha
      obtain ⟨_, s, hsS, hsum⟩ := ha
      refine ⟨toZ s, Finset.mem_image_of_mem toZ hsS, ?_⟩
      have heq : toZ a + toZ s = toZ ((a + s) % m) := by
        simp only [toZ, ← Nat.cast_add, ZMod.natCast_mod]
      rw [heq]
      exact Finset.mem_image_of_mem toZ hsum
    · rintro ⟨y, hy, hxy⟩
      obtain ⟨s, hsS, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨r, hrR, hrEq⟩ := Finset.mem_image.mp hxy
      refine Finset.mem_image.mpr ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
      simp only [diffRes, Finset.mem_filter, Finset.mem_range]
      refine ⟨ZMod.val_lt x, s, hsS, ?_⟩
      have hmod : ((x.val + s) % m : ℕ) = r := by
        simp only [toZ] at hrEq
        have h1 : (((x.val + s) % m : ℕ) : ZMod m) = (r : ZMod m) := by
          rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val, ← hrEq]
        have hv := congrArg ZMod.val h1
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ hp.pos),
            Nat.mod_eq_of_lt (hR r hrR)] at hv
        exact hv
      rwa [hmod]
  obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < SZ.card)
  have hSub : RZ.image (fun r => r - y₁) ⊆ DZ := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    exact (hDZ_mem _).mpr ⟨y₁, hy₁, by simpa using hr⟩
  have hImgCard : (RZ.image (fun r => r - y₁)).card = RZ.card :=
    Finset.card_image_of_injective RZ (fun a b h => sub_left_inj.mp h)
  have hLe : RZ.card ≤ DZ.card := by rw [← hImgCard]; exact Finset.card_le_card hSub
  by_contra hlt
  have hEqCard : DZ.card = RZ.card := by omega
  have hEqSet : RZ.image (fun r => r - y₁) = DZ :=
    Finset.eq_of_subset_of_card_le hSub (by omega)
  have hStep : ∀ r ∈ RZ, r + (y₁ - y₂) ∈ RZ := by
    intro r hr
    have hmem : r - y₂ ∈ DZ := (hDZ_mem _).mpr ⟨y₂, hy₂, by simpa using hr⟩
    rw [← hEqSet] at hmem
    obtain ⟨r', hr', heq⟩ := Finset.mem_image.mp hmem
    have : r + (y₁ - y₂) = r' := by linear_combination -heq
    rwa [this]
  obtain ⟨r₀Nat, hr₀Nat⟩ := hRne
  have hr₀ : toZ r₀Nat ∈ RZ := Finset.mem_image_of_mem toZ hr₀Nat
  have hIter : ∀ t : ℕ, toZ r₀Nat + (t : ZMod m) * (y₁ - y₂) ∈ RZ := by
    intro t
    induction t with
    | zero => simpa using hr₀
    | succ t ih =>
      have : toZ r₀Nat + ((t + 1 : ℕ) : ZMod m) * (y₁ - y₂) =
          (toZ r₀Nat + (t : ZMod m) * (y₁ - y₂)) + (y₁ - y₂) := by push_cast; ring
      rw [this]; exact hStep _ ih
  have hdne : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr hne
  have hAll : Finset.univ ⊆ RZ := by
    intro z _
    let t := ((z - toZ r₀Nat) * (y₁ - y₂)⁻¹).val
    have ht := hIter t
    have hcast : (t : ZMod m) = (z - toZ r₀Nat) * (y₁ - y₂)⁻¹ := ZMod.natCast_zmod_val _
    rw [hcast, mul_assoc, inv_mul_cancel₀ hdne, mul_one, add_sub_cancel] at ht
    exact ht
  have hCardAll := Finset.card_le_card hAll
  rw [Finset.card_univ, ZMod.card, hRZcard] at hCardAll
  omega

/-- Shifted target residues `{(r - r₀) mod m | r ∈ R}`. -/
def shiftRes (m : ℕ) (R : Finset ℕ) (r₀ : ℤ) : Finset ℕ :=
  R.image fun r : ℕ => (((r : ℤ) - r₀) % (m : ℤ)).toNat

theorem shiftRes_subset_range {m : ℕ} (hm : 0 < m) (R : Finset ℕ) (r₀ : ℤ) :
    shiftRes m R r₀ ⊆ Finset.range m := by
  intro a ha
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ha
  rw [Finset.mem_range]
  have hmZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
  have hlt := Int.emod_lt_of_pos ((r : ℤ) - r₀) hmZ
  omega

theorem shiftRes_card {m : ℕ} (hm : 0 < m) {R : Finset ℕ} (hR : ∀ r ∈ R, r < m) (r₀ : ℤ) :
    (shiftRes m R r₀).card = R.card := by
  rw [shiftRes, Finset.card_image_iff]
  intro a ha b hb heq
  have hmZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
  have h1 : (((a : ℤ) - r₀) % (m : ℤ)) = (((b : ℤ) - r₀) % (m : ℤ)) := by
    dsimp only at heq
    have ha0 := Int.emod_nonneg ((a : ℤ) - r₀) (ne_of_gt hmZ)
    have hb0 := Int.emod_nonneg ((b : ℤ) - r₀) (ne_of_gt hmZ)
    omega
  have h2 : ((a : ℤ) % (m : ℤ)) = ((b : ℤ) % (m : ℤ)) := by
    have hc : (a : ℤ) - r₀ ≡ (b : ℤ) - r₀ [ZMOD (m : ℤ)] := h1
    have hadd := hc.add_right r₀
    rw [sub_add_cancel, sub_add_cancel] at hadd
    exact hadd
  have haLt := hR a ha; have hbLt := hR b hb
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg a) (Int.ofNat_lt.mpr haLt),
      Int.emod_eq_of_lt (Int.natCast_nonneg b) (Int.ofNat_lt.mpr hbLt)] at h2
  exact Int.ofNat.inj h2

theorem inRes_shiftRes_iff {m : ℕ} (hm : 0 < m) {R : Finset ℕ} (_hR : ∀ r ∈ R, r < m)
    (r₀ z : ℤ) :
    InRes m (shiftRes m R r₀) z ↔ InRes m R (z + r₀) := by
  have hmZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
  constructor
  · rintro ⟨a, ha, hcon⟩
    obtain ⟨r, hrR, rfl⟩ := Finset.mem_image.mp ha
    refine ⟨r, hrR, ?_⟩
    have h0 := Int.emod_nonneg ((r : ℤ) - r₀) (ne_of_gt hmZ)
    have hcon' : z ≡ ((r : ℤ) - r₀) % (m : ℤ) [ZMOD (m : ℤ)] := by
      rwa [Int.toNat_of_nonneg h0] at hcon
    have hcon'' : z ≡ (r : ℤ) - r₀ [ZMOD (m : ℤ)] := hcon'.trans (Int.mod_modEq _ _)
    simpa [sub_add_cancel] using hcon''.add_right r₀
  · rintro ⟨r, hrR, hcon⟩
    refine ⟨(((r : ℤ) - r₀) % (m : ℤ)).toNat, Finset.mem_image_of_mem _ hrR, ?_⟩
    have h0 := Int.emod_nonneg ((r : ℤ) - r₀) (ne_of_gt hmZ)
    rw [Int.toNat_of_nonneg h0]
    have h1 : z ≡ (r : ℤ) - r₀ [ZMOD (m : ℤ)] := by
      simpa [add_sub_cancel_right] using hcon.sub_right r₀
    exact h1.trans (Int.mod_modEq _ _).symm

/-- Pigeonhole lemma: if `S ⊆ {0, …, m-1}` has size `> m - |R|`, then for every integer `a`
some `s ∈ S` hits `R` modulo `m`. -/
theorem many_residues_hit_nat {m : ℕ} (hm : 0 < m) {R S : Finset ℕ}
    (hR : ∀ r ∈ R, r < m) (hS : ∀ s ∈ S, s < m) (hcard : m - R.card < S.card) (a : ℤ) :
    ∃ s ∈ S, InRes m R (a + (s : ℤ)) := by
  classical
  by_contra hn
  push Not at hn
  let f : ℕ → ℕ := fun s => ((a + (s : ℤ)) % (m : ℤ)).toNat
  have hsub : S.image f ⊆ (Finset.range m) \ R := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_sdiff, Finset.mem_range]
    have hmZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
    have hlt := Int.emod_lt_of_pos (a + (s : ℤ)) hmZ
    refine ⟨by dsimp only [f]; omega, fun hr => hn s hs ((inRes_iff_mod_mem hm hR _).mpr hr)⟩
  have hinj : Set.InjOn f S := by
    intro s₁ hs₁ s₂ hs₂ heq
    have hmZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
    have h0₁ := Int.emod_nonneg (a + (s₁ : ℤ)) (ne_of_gt hmZ)
    have h0₂ := Int.emod_nonneg (a + (s₂ : ℤ)) (ne_of_gt hmZ)
    have hmod : (a + (s₁ : ℤ)) % (m : ℤ) = (a + (s₂ : ℤ)) % (m : ℤ) := by
      dsimp [f] at heq; omega
    have hcon : a + (s₁ : ℤ) ≡ a + (s₂ : ℤ) [ZMOD (m : ℤ)] := hmod
    have hcon' : (s₁ : ℤ) ≡ (s₂ : ℤ) [ZMOD (m : ℤ)] := by simpa using hcon.sub_left a
    change (s₁ : ℤ) % (m : ℤ) = (s₂ : ℤ) % (m : ℤ) at hcon'
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (hS s₁ hs₁)),
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (hS s₂ hs₂))] at hcon'
    exact Int.ofNat.inj hcon'
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hc
  have hRsub : R ⊆ Finset.range m := fun r hr => Finset.mem_range.mpr (hR r hr)
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hRsub, Finset.card_range] at hc
  omega

/-! ## `fam₂` and `fam₁` instances -/

/-- `fam₂` instance for a multi-residue point `p = (α, β)` with observed B-residues `S`. -/
def fam2Inst (F : Form1) (p : ℤ × ℤ) (S : Finset ℕ) : RInst :=
  queryA F p (diffRes F.m F.R S)

theorem fam2Inst_valid (F : Form1) (p : ℤ × ℤ) (S : Finset ℕ) (hF : F.Valid) :
    (fam2Inst F p S).Valid :=
  validA F p _ hF (diffRes_subset_range F.m F.R S)

theorem fam2Inst_sound (F : Form1) (p : ℤ × ℤ) (S : Finset ℕ) (hF : F.Valid)
    (_lift : ∀ s ∈ S, ∃ xB, F.RelB p.1 p.2 xB ∧ F.γB ⬝ᵥ xB ≡ (s : ℤ) [ZMOD (F.m : ℤ)])
    (xA : Fin F.nA → ℤ) (hxA : (fam2Inst F p S).IsSol xA) :
    ∃ s ∈ S, ∀ xB, F.RelB p.1 p.2 xB → F.γB ⬝ᵥ xB ≡ (s : ℤ) [ZMOD (F.m : ℤ)] →
      F.IsSol xA xB := by
  have hrelA : F.RelA p.1 p.2 xA := (relaxedA F p _ xA).mp hxA.1
  have hin : InRes F.m (diffRes F.m F.R S) (F.γA ⬝ᵥ xA) := hxA.2
  obtain ⟨s, hsS, hhit⟩ := (inRes_diffRes_iff hF.2.2.1 hF.2.2.2 (F.γA ⬝ᵥ xA)).mp hin
  refine ⟨s, hsS, fun xB hrelB hγB => ?_⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i; have := hrelA.1 i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hrelB.2]; linarith
  · intro i; have := hrelB.1 i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hrelA.2]; linarith
  · obtain ⟨r, hrR, hcon⟩ := hhit
    exact ⟨r, hrR, (Int.ModEq.add_left (F.γA ⬝ᵥ xA) hγB).trans hcon⟩

theorem fam2Inst_complete (F : Form1) (p : ℤ × ℤ) (S : Finset ℕ) (hF : F.Valid)
    (xA : Fin F.nA → ℤ) (xB : Fin F.nB → ℤ) (hsol : F.IsSol xA xB)
    (hp : (F.f ⬝ᵥ xB, F.h ⬝ᵥ xA) = p)
    (hmem : ((F.γB ⬝ᵥ xB) % (F.m : ℤ)).toNat ∈ S) :
    (fam2Inst F p S).IsSol xA := by
  have hrelA : F.RelA p.1 p.2 xA := by
    have hp1 : F.f ⬝ᵥ xB = p.1 := congrArg Prod.fst hp
    have hp2 : F.h ⬝ᵥ xA = p.2 := congrArg Prod.snd hp
    refine ⟨fun i => ?_, hp2⟩
    have := hsol.1.1 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp1] at this
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith
  refine ⟨(relaxedA F p _ xA).mpr hrelA, ?_⟩
  change InRes F.m (diffRes F.m F.R S) (F.γA ⬝ᵥ xA)
  rw [inRes_diffRes_iff hF.2.2.1 hF.2.2.2]
  refine ⟨((F.γB ⬝ᵥ xB) % (F.m : ℤ)).toNat, hmem, ?_⟩
  obtain ⟨r, hrR, hcon⟩ := hsol.2
  refine ⟨r, hrR, ?_⟩
  have hmZ : (0 : ℤ) < (F.m : ℤ) := Int.natCast_pos.mpr hF.2.2.1
  have h0 := Int.emod_nonneg (F.γB ⬝ᵥ xB) (ne_of_gt hmZ)
  rw [Int.toNat_of_nonneg h0]
  exact ((Int.mod_modEq (F.γB ⬝ᵥ xB) (F.m : ℤ)).add_left (F.γA ⬝ᵥ xA)).trans hcon

/-- Linear residue value `(r₀ + r₁ α + r₂ β) mod m` in `{0, …, m - 1}`. -/
def linVal (m : ℕ) (r₀ r₁ r₂ : ℤ) (p : ℤ × ℤ) : ℕ :=
  ((r₀ + r₁ * p.1 + r₂ * p.2) % (m : ℤ)).toNat

/-- `fam₁` instance for a verified linear sub-pattern `(ℓ', u', r₀, r₁, r₂)` on `nA + 1` variables
`(x_A, α)` after eliminating `y₂ = h⊤x_A`. -/
def fam1Inst (F : Form1) (ℓ' u' : Fin 3 → ℤ) (r₀ r₁ r₂ : ℤ) : RInst where
  k := F.kA + 6
  n := F.nA + 1
  T := sideMat F.A F.e F.h
  b := Fin.append F.bA (rhsA ℓ' u')
  m := F.m
  γ := Fin.snoc (fun j => F.γA j + r₂ * F.h j) r₁
  R := shiftRes F.m F.R r₀

theorem fam1Inst_valid (F : Form1) (ℓ' u' : Fin 3 → ℤ) (r₀ r₁ r₂ : ℤ) (hF : F.Valid) :
    (fam1Inst F ℓ' u' r₀ r₁ r₂).Valid :=
  ⟨sideA_tu F hF, hF.2.2.1, fun _ hr => Finset.mem_range.mp (shiftRes_subset_range hF.2.2.1 F.R r₀ hr)⟩

theorem fam1Inst_card (F : Form1) (ℓ' u' : Fin 3 → ℤ) (r₀ r₁ r₂ : ℤ) (hF : F.Valid) :
    (fam1Inst F ℓ' u' r₀ r₁ r₂).R.card = F.R.card :=
  shiftRes_card hF.2.2.1 hF.2.2.2 r₀

theorem fam1Inst_gamma_dot (F : Form1) (ℓ' u' : Fin 3 → ℤ) (r₀ r₁ r₂ : ℤ)
    (y : Fin (F.nA + 1) → ℤ) :
    (fam1Inst F ℓ' u' r₀ r₁ r₂).γ ⬝ᵥ y =
      F.γA ⬝ᵥ init y + r₁ * y (Fin.last F.nA) + r₂ * (F.h ⬝ᵥ init y) := by
  show (Fin.snoc (α := fun _ => ℤ) (fun j => F.γA j + r₂ * F.h j) r₁) ⬝ᵥ y = _
  rw [dotProduct, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, dotProduct, init]
  have hsplit : ∑ i : Fin F.nA, (F.γA i + r₂ * F.h i) * y i.castSucc =
      (∑ i : Fin F.nA, F.γA i * y i.castSucc) + r₂ * (∑ i : Fin F.nA, F.h i * y i.castSucc) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  linarith

/-- Soundness of `fam₁`: any solution `y` of `fam1Inst` projects to `xA = init y` and point
`p = (y last, h⊤xA) ∈ hexagon ℓ' u'`, which combines with any B-witness attaining `linVal` at `p`. -/
theorem fam1Inst_sound (F : Form1) (ℓ' u' : Fin 3 → ℤ) (r₀ r₁ r₂ : ℤ) (hF : F.Valid)
    (y : Fin (F.nA + 1) → ℤ) (hy : (fam1Inst F ℓ' u' r₀ r₁ r₂).IsSol y) :
    let xA := init y
    let p : ℤ × ℤ := (y (Fin.last F.nA), F.h ⬝ᵥ xA)
    p ∈ hexagon ℓ' u' ∧ F.RelA p.1 p.2 xA ∧
    ∀ xB, F.RelB p.1 p.2 xB → F.γB ⬝ᵥ xB ≡ (linVal F.m r₀ r₁ r₂ p : ℤ) [ZMOD (F.m : ℤ)] →
      F.IsSol xA xB := by
  intro xA p
  have hFeasA : FeasA F ℓ' u' y := hy.1
  have hmem : p ∈ sideSetA F ℓ' u' := (mem_sideSetA F ℓ' u' p).mpr ⟨y, hFeasA, rfl, rfl⟩
  have hpHex : p ∈ hexagon ℓ' u' := hmem.2
  have hrelA : F.RelA p.1 p.2 xA := by
    have hle := (sideMat_le_iff F.A F.e F.h F.bA (rhsA ℓ' u') y).mp hFeasA
    refine ⟨fun i => ?_, rfl⟩
    have := hle.1 i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith
  refine ⟨hpHex, hrelA, fun xB hrelB hγB => ?_⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i; have := hrelA.1 i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hrelB.2]; linarith
  · intro i; have := hrelB.1 i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hrelA.2]; linarith
  · have hin : InRes F.m F.R ((fam1Inst F ℓ' u' r₀ r₁ r₂).γ ⬝ᵥ y + r₀) :=
      (inRes_shiftRes_iff hF.2.2.1 hF.2.2.2 r₀ _).mp hy.2
    rw [fam1Inst_gamma_dot] at hin
    obtain ⟨r, hrR, hcon⟩ := hin
    refine ⟨r, hrR, ?_⟩
    have hmZ : (0 : ℤ) < (F.m : ℤ) := Int.natCast_pos.mpr hF.2.2.1
    have h0 := Int.emod_nonneg (r₀ + r₁ * p.1 + r₂ * p.2) (ne_of_gt hmZ)
    have hlin : (linVal F.m r₀ r₁ r₂ p : ℤ) ≡ r₀ + r₁ * p.1 + r₂ * p.2 [ZMOD (F.m : ℤ)] := by
      unfold linVal; rw [Int.toNat_of_nonneg h0]; exact Int.mod_modEq _ _
    have hγB' : F.γB ⬝ᵥ xB ≡ r₀ + r₁ * p.1 + r₂ * p.2 [ZMOD (F.m : ℤ)] := hγB.trans hlin
    have hsum : F.γA ⬝ᵥ xA + F.γB ⬝ᵥ xB ≡
        F.γA ⬝ᵥ xA + (r₀ + r₁ * p.1 + r₂ * p.2) [ZMOD (F.m : ℤ)] :=
      Int.ModEq.add_left (F.γA ⬝ᵥ xA) hγB'
    have heq : F.γA ⬝ᵥ xA + (r₀ + r₁ * p.1 + r₂ * p.2) =
        F.γA ⬝ᵥ init y + r₁ * y (Fin.last F.nA) + r₂ * (F.h ⬝ᵥ init y) + r₀ := by
      dsimp [p, xA]; ring
    rw [heq] at hsum
    exact hsum.trans hcon

/-- Completeness of `fam₁`: any solution `(xA, xB)` covered by `linPat F.m r₀ r₁ r₂` on
`hexagon ℓ' u'` lifts to a solution `Fin.snoc xA (F.f ⬝ᵥ xB)` of `fam1Inst`. -/
theorem fam1Inst_complete (F : Form1) (ℓ' u' : Fin 3 → ℤ) (r₀ r₁ r₂ : ℤ) (hF : F.Valid)
    (xA : Fin F.nA → ℤ) (xB : Fin F.nB → ℤ) (hsol : F.IsSol xA xB)
    (hpHex : (F.f ⬝ᵥ xB, F.h ⬝ᵥ xA) ∈ hexagon ℓ' u')
    (hcov : linPat F.m r₀ r₁ r₂ (F.f ⬝ᵥ xB, F.h ⬝ᵥ xA) =
      {((F.γB ⬝ᵥ xB) % (F.m : ℤ)).toNat}) :
    (fam1Inst F ℓ' u' r₀ r₁ r₂).IsSol (Fin.snoc xA (F.f ⬝ᵥ xB)) := by
  let y := Fin.snoc (α := fun _ => ℤ) xA (F.f ⬝ᵥ xB)
  have hinit : init y = xA := init_snoc xA (F.f ⬝ᵥ xB)
  have hlast : y (Fin.last F.nA) = F.f ⬝ᵥ xB := Fin.snoc_last _ _
  have hFeasA : FeasA F ℓ' u' y := by
    rw [FeasA, sideMat_le_iff, rowVal_le_iff]
    simp only [hinit, hlast, rhsA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun i => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := hsol.1.1 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
      linarith
    · exact hpHex.2.2.2.2.2
    · linarith [hpHex.2.2.2.2.1]
    · exact hpHex.2.2.2.1
    · linarith [hpHex.2.2.1]
    · linarith [hpHex.2.1]
    · linarith [hpHex.1]
  refine ⟨hFeasA, ?_⟩
  change InRes F.m (shiftRes F.m F.R r₀) ((fam1Inst F ℓ' u' r₀ r₁ r₂).γ ⬝ᵥ y)
  rw [inRes_shiftRes_iff hF.2.2.1 hF.2.2.2 r₀, fam1Inst_gamma_dot, hinit, hlast]
  have hmZ : (0 : ℤ) < (F.m : ℤ) := Int.natCast_pos.mpr hF.2.2.1
  have hmodEq : (r₀ + r₁ * (F.f ⬝ᵥ xB) + r₂ * (F.h ⬝ᵥ xA)) % (F.m : ℤ) =
      (F.γB ⬝ᵥ xB) % (F.m : ℤ) := by
    have hval := Finset.singleton_injective hcov
    dsimp only [linPat] at hval
    have h0L := Int.emod_nonneg (r₀ + r₁ * (F.f ⬝ᵥ xB) + r₂ * (F.h ⬝ᵥ xA)) (ne_of_gt hmZ)
    have h0R := Int.emod_nonneg (F.γB ⬝ᵥ xB) (ne_of_gt hmZ)
    omega
  have hconB : r₀ + r₁ * (F.f ⬝ᵥ xB) + r₂ * (F.h ⬝ᵥ xA) ≡ F.γB ⬝ᵥ xB [ZMOD (F.m : ℤ)] := hmodEq
  obtain ⟨r, hrR, hcon⟩ := hsol.2
  refine ⟨r, hrR, ?_⟩
  have heq : F.γA ⬝ᵥ xA + r₁ * (F.f ⬝ᵥ xB) + r₂ * (F.h ⬝ᵥ xA) + r₀ =
      F.γA ⬝ᵥ xA + (r₀ + r₁ * (F.f ⬝ᵥ xB) + r₂ * (F.h ⬝ᵥ xA)) := by ring
  rw [heq]
  exact (Int.ModEq.add_left (F.γA ⬝ᵥ xA) hconB).trans hcon

end CongruencyTU.M09
