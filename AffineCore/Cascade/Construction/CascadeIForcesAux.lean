/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Statement.LayerFields
import AffineCore.Design.Statement.Planar
import AffineCore.Cascade.Statement.ClassAlgebra
import AffineCore.Cascade.Construction.Lem58aAux
import AffineCore.Cascade.Framework.Calculus
import AffineCore.Cascade.Statement.Levels
import AffineCore.Cascade.Construction.Lem53BridgeAux
import AffineCore.Cascade.Framework.AmpMatrix
import AffineCore.Cascade.Construction.CascIOwnedGlueAux
import AffineCore.Cascade.Construction.Prop57iSupportAux
public import AffineCore.Cascade.Construction.Lem58aPlantAux

/-!
# Parity, planting and support of the layer forces

The forces of a layer are the residuals `Planar.Etheta` and `Planar.Eomega` of its summed levels,
lifted to space. Part (i) of the cascade lemma asks that they be odd and even in `x`
(`forceTheta_odd`, `forceOmega_even`), vanish before planting (`CascadeClasses.Early`) and outside
the tube (`OffTube`), and be smooth on `[0, T*) × ℝ²`. Each property passes through the operators of
the natural coordinates and the level recursion, and the last sections glue smoothness across the
planting time (`contDiffOn_natural_of_early`) and show that the lifts only depend on the flow maps
after planting.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.CascadeIForcesAux

open BoussinesqBlowup
open AffineCore.TwoScale
open AffineCore.CascadeClasses (dd dirA natural dperp Js brA)
open AffineCore.CascadeClasses (OffTube Early)

open AffineCore.Construction.Cascade.JointReflection in
/-- Signs `ε` in `s` and `ε'` in `a` give the joint sign `ε ε'`. -/
private theorem jp_of_biParity {ε ε' : ℝ} {Φ : ℝ × ℝ × R2 → ℝ} (h : Cascade.BiParity ε ε' Φ) :
    Framework.Cascade.HasParity jNegL (ε * ε') Φ := by
  intro x
  change Φ (x.1, -x.2.1, -x.2.2) = (ε * ε') • Φ x
  have h1 := h.1 (x.1, x.2.1, -x.2.2)
  have h2 := h.2 x
  simp only at h1
  rw [h1, h2, smul_eq_mul, mul_assoc]

open AffineCore.Construction.Cascade.JointReflection in
/-- A finite sum of functions with the same joint sign has that sign. -/
private theorem jp_fsum {ε : ℝ} {ι : Type} (s : Finset ι) {f : ι → ℝ × ℝ × R2 → ℝ}
    (h : ∀ i ∈ s, Framework.Cascade.HasParity jNegL ε (f i)) :
    Framework.Cascade.HasParity jNegL ε (fun z ↦ ∑ i ∈ s, f i z) := by
  intro x
  change ∑ i ∈ s, f i (jNegL x) = ε • ∑ i ∈ s, f i x
  rw [smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i hi ↦ by rw [h i hi x, smul_eq_mul])

/-- `epsSign n * epsSign n = 1`. -/
theorem epsSign_mul_self (n : ℕ) : Cascade.epsSign n * Cascade.epsSign n = 1 := by
  unfold Cascade.epsSign
  rw [← mul_pow]; norm_num

open AffineCore.Construction.Cascade.JointReflection in
/-- The sum of temperatures with the level parities is odd under the joint reflection. -/
private theorem jp_sumUpTo_odd {J : ℕ} {V : ℕ → ℝ × ℝ × R2 → ℝ}
    (h : ∀ n, n ≤ J → Cascade.BiParity (-Cascade.epsSign n) (Cascade.epsSign n) (V n)) :
    Framework.Cascade.HasParity jNegL (-1) (Fields.sumUpTo J V) :=
  jp_fsum _ (fun n hn ↦ by
    have := jp_of_biParity (h n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)))
    rwa [Framework.Cascade.neg_lsign_mul_lsign] at this)

open AffineCore.Construction.Cascade.JointReflection in
/-- The sum of stream functions with the level parities is even under the joint reflection. -/
private theorem jp_sumUpTo_even {J : ℕ} {Ψ : ℕ → ℝ × ℝ × R2 → ℝ}
    (h : ∀ n, n ≤ J → Cascade.BiParity (Cascade.epsSign n) (Cascade.epsSign n) (Ψ n)) :
    Framework.Cascade.HasParity jNegL 1 (Fields.sumUpTo J Ψ) :=
  jp_fsum _ (fun n hn ↦ by
    have := jp_of_biParity (h n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)))
    rwa [epsSign_mul_self] at this)

/-- The lifted temperature residual of the summed levels is odd in `x`, given the level parities. -/
theorem forceTheta_odd {J : ℕ} {V Ψ : ℕ → ℝ × ℝ × R2 → ℝ}
    (hV : ∀ n, n ≤ J → Cascade.BiParity (-Cascade.epsSign n) (Cascade.epsSign n) (V n))
    (hΨ : ∀ n, n ≤ J → Cascade.BiParity (Cascade.epsSign n) (Cascade.epsSign n) (Ψ n))
    (N : ℝ) (ζ : ℝ → R2) (M Minv : ℝ → Mat2) (p : R2) (G : ℝ → R2) (T : Set ℝ) :
    Planar.OddOn T (fun t x ↦ natural N ζ Minv
      (Planar.Etheta N M Minv p G (Fields.sumUpTo J V) (Fields.sumUpTo J Ψ)) (t, x)) :=
  fun t _ x ↦
    JointReflection.Etheta_natural_odd (jp_sumUpTo_odd hV) (jp_sumUpTo_even hΨ) N ζ M Minv p G t x

/-- The lifted vorticity residual of the summed levels is even in `x`, given the level parities. -/
theorem forceOmega_even {J : ℕ} {V Ψ : ℕ → ℝ × ℝ × R2 → ℝ}
    (hV : ∀ n, n ≤ J → Cascade.BiParity (-Cascade.epsSign n) (Cascade.epsSign n) (V n))
    (hΨ : ∀ n, n ≤ J → Cascade.BiParity (Cascade.epsSign n) (Cascade.epsSign n) (Ψ n))
    (N : ℝ) (ζ : ℝ → R2) (Minv : ℝ → Mat2) (p : R2) (T : Set ℝ) :
    Planar.EvenOn T (fun t x ↦ natural N ζ Minv
      (Planar.Eomega N Minv p (Fields.sumUpTo J V) (Fields.sumUpTo J Ψ)) (t, x)) :=
  fun t _ x ↦ JointReflection.Eomega_natural_even (jp_sumUpTo_odd hV)
    (jp_sumUpTo_even hΨ) N ζ Minv p t x

/-- The temperature residual of functions that vanish before planting vanishes then. -/
theorem earlyT_Etheta {tin : ℝ} {V Ψ : ℝ × ℝ × R2 → ℝ} (hV : Early tin V) (hΨ : Early tin Ψ)
    (N : ℝ) (M Minv : ℝ → Mat2) (p : R2) (G : ℝ → R2) :
    Early tin (Planar.Etheta N M Minv p G V Ψ) := by
  intro z hz
  change dT V z + N * inner ℝ (Mat2.perp (covec (Minv z.1) p)) (G z.1) * dS Ψ z
      + (-(dA 1 Ψ z) * (gTilde (M z.1) (G z.1)) 0 + dA 0 Ψ z * (gTilde (M z.1) (G z.1)) 1)
      + brN N p Ψ V z = 0
  rw [LayerResidualEarly.early_dT hV z hz, LayerResidualEarly.early_dS hΨ z hz,
      LayerResidualEarly.early_dA hΨ 1 z hz, LayerResidualEarly.early_dA hΨ 0 z hz,
    LayerResidualEarly.early_brN hΨ hV N p z hz]
  ring

/-- A sum of levels that vanish before planting vanishes then. -/
theorem earlyT_sumUpTo {tin : ℝ} {J : ℕ} {V : ℕ → ℝ × ℝ × R2 → ℝ}
    (h : ∀ n, n ≤ J → Early tin (V n)) : Early tin (Fields.sumUpTo J V) :=
  CascadeClasses.Early.fsum _ (fun n hn ↦ h n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)))

/-- The lift of a function that vanishes before planting vanishes at times up to planting. -/
theorem natural_eq_zero_of_earlyT {tin : ℝ} {Φ : ℝ × ℝ × R2 → ℝ} (h : Early tin Φ) (N : ℝ)
    (ζ : ℝ → R2) (Minv : ℝ → Mat2) {t : ℝ} (ht : t ≤ tin) (x : R2) :
    natural N ζ Minv Φ (t, x) = 0 :=
  h _ ht

/-- The temperature residual of functions that vanish for `|a| > ℓ` vanishes there. -/
theorem offA_Etheta {ℓ : ℝ} {V Ψ : ℝ × ℝ × R2 → ℝ} (hV : OffTube ℓ V) (hΨ : OffTube ℓ Ψ) (N : ℝ)
    (M Minv : ℝ → Mat2) (p : R2) (G : ℝ → R2) :
    OffTube ℓ (Planar.Etheta N M Minv p G V Ψ) := by
  intro z hz
  change dT V z + N * inner ℝ (Mat2.perp (covec (Minv z.1) p)) (G z.1) * dS Ψ z
      + (-(dA 1 Ψ z) * (gTilde (M z.1) (G z.1)) 0 + dA 0 Ψ z * (gTilde (M z.1) (G z.1)) 1)
      + brN N p Ψ V z = 0
  rw [JointReflection.vo_dT hV z hz, JointReflection.vo_dS hΨ z hz, JointReflection.vo_dA hΨ 1 z hz,
      JointReflection.vo_dA hΨ 0 z hz,
    JointReflection.vo_brN hΨ hV N p z hz]
  ring

/-- The vorticity residual of functions that vanish for `|a| > ℓ` vanishes there. -/
theorem offA_Eomega {ℓ : ℝ} {V Ψ : ℝ × ℝ × R2 → ℝ} (hV : OffTube ℓ V) (hΨ : OffTube ℓ Ψ) (N : ℝ)
    (Minv : ℝ → Mat2) (p : R2) : OffTube ℓ (Planar.Eomega N Minv p V Ψ) := by
  have hZ := JointReflection.vo_DeltaNMAt hΨ N Minv p
  intro z hz
  change dT (fun ζ' ↦ DeltaNMAt N (Minv ζ'.1) p Ψ ζ') z
      + brN N p Ψ (fun ζ' ↦ DeltaNMAt N (Minv ζ'.1) p Ψ ζ') z
      - N * (covec (Minv z.1) p) 0 * dS V z
      - ∑ k : Fin 2, (eTilde (Minv z.1) 0) k * dA k V z = 0
  rw [JointReflection.vo_dT hZ z hz, JointReflection.vo_brN hΨ hZ N p z hz,
      JointReflection.vo_dS hV z hz,
    Finset.sum_eq_zero (fun k _ ↦ by rw [JointReflection.vo_dA hV k z hz, mul_zero])]
  ring

/-- A sum of levels that vanish for `|a| > ℓ` vanishes there. -/
theorem offA_sumUpTo {ℓ : ℝ} {J : ℕ} {V : ℕ → ℝ × ℝ × R2 → ℝ}
    (h : ∀ n, n ≤ J → OffTube ℓ (V n)) : OffTube ℓ (Fields.sumUpTo J V) :=
  CascadeClasses.OffTube.fsum _ (fun n hn ↦ h n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)))

/-- The lift of a function that vanishes for `|a| > ℓ` vanishes outside the tube. -/
theorem natural_eq_zero_off_tube {ℓ : ℝ} {Φ : ℝ × ℝ × R2 → ℝ} (h : OffTube ℓ Φ) (N : ℝ)
    (ζ : ℝ → R2) (Minv : ℝ → Mat2) (t : ℝ) {x : R2} (hx : x ∉ tube (Minv t) ℓ) :
    natural N ζ Minv Φ (t, x) = 0 :=
  h _ (lt_of_not_ge hx)

/-- The tube `{x : |Minv x| ≤ ℓ}` is closed. -/
private theorem isClosed_tube (Minv : Mat2) (ℓ : ℝ) : IsClosed (tube Minv ℓ) :=
  isClosed_le (continuous_norm.comp Minv.continuous) continuous_const

/-- A function that vanishes outside the tube has its support in the tube. -/
theorem tsupport_subset_tube {f : R2 → ℝ} {Minv : Mat2} {ℓ : ℝ}
    (h : ∀ x, x ∉ tube Minv ℓ → f x = 0) : tsupport f ⊆ tube Minv ℓ :=
  closure_minimal (fun x hx ↦ by_contra fun hxt ↦ hx (h x hxt)) (isClosed_tube Minv ℓ)

section Levels
open AffineCore.CascadeClasses AffineCore.Cascade

/-- The two sources of level `n ≥ 1` vanish for `|a| > ℓ` when the levels below do. -/
private theorem offA_lv_sources {ℓ : ℝ} (L : LayerCoeffs) {Y : ℕ → LevelPair} {n : ℕ} (hn : 1 ≤ n)
    (hY : ∀ j, j < n → OffTube ℓ (lvV Y j) ∧ OffTube ℓ (lvW Y j)) :
    OffTube ℓ (AffineCore.Cascade.Stheta L Y n) ∧ OffTube ℓ (AffineCore.Cascade.Stomega L Y n) := by
  have hΨ : ∀ j, j < n → OffTube ℓ (PsiLv L Y j) :=
    fun j hj ↦ SourcesOffTube.OffTube.Psi L (hY j hj).2
  have hZf : ∀ j, j < n → OffTube ℓ (Zflat L Y j) := fun j hj ↦ by
    match j, hj with
    | 0, _ => exact CascadeClasses.OffTube.zero ℓ
    | 1, hj =>
        exact CascadeClasses.OffTube.mul_right (CascadeClasses.OffTube.D1 L.cp (hΨ 0 (by omega))) _
    | q + 2, hj =>
      exact CascadeClasses.OffTube.add
          (CascadeClasses.OffTube.mul_right
            (CascadeClasses.OffTube.D1 L.cp (hΨ (q + 1) (by omega))) _)
        (CascadeClasses.OffTube.DeltaM L.Cm (hΨ q (by omega)))
  have hZq : ∀ j, j < n → OffTube ℓ (Zq L Y j) := fun j hj ↦
    CascadeClasses.OffTube.add
      (CascadeClasses.OffTube.mul_right
        (CascadeClasses.OffTube.dd (CascadeClasses.OffTube.dd (hΨ j hj) _) _) _) (hZf j hj)
  have hlt : n - 1 < n := by omega
  have hT1 : OffTube ℓ (termT1 L Y n) :=
    CascadeClasses.OffTube.add
      (CascadeClasses.OffTube.mul_left
        (CascadeClasses.OffTube.neg (CascadeClasses.OffTube.dd (hΨ _ hlt) _)) _)
      (CascadeClasses.OffTube.mul_left (CascadeClasses.OffTube.dd (hΨ _ hlt) _) _)
  have hT2 : OffTube ℓ (termT2 L Y n) :=
    CascadeClasses.OffTube.mul_right (CascadeClasses.OffTube.fsum _ (fun i hi ↦
      CascadeClasses.OffTube.Js (hΨ i (Finset.mem_range.1 hi)) (hY (n - 1 - i) (by omega)).1 L.p)) _
  have hT3 : OffTube ℓ (termT3 L Y n) :=
    CascadeClasses.OffTube.fsum _ (fun i hi ↦
      CascadeClasses.OffTube.brA (hΨ i (by have := Finset.mem_range.1 hi; omega)) _)
  have hU1 : OffTube ℓ (termU1 L Y n) :=
    CascadeClasses.OffTube.dd
        (CascadeClasses.OffTube.mul_right (CascadeClasses.OffTube.D1 L.cp (hΨ _ hlt)) _) _
  have hU2 : OffTube ℓ (termU2 L Y n) := by
    match n, hΨ with
    | 0, _ => exact CascadeClasses.OffTube.zero ℓ
    | 1, _ => exact CascadeClasses.OffTube.zero ℓ
    | m + 2, hΨ =>
        exact CascadeClasses.OffTube.dd (CascadeClasses.OffTube.DeltaM L.Cm (hΨ m (by omega))) _
  have hU3 : OffTube ℓ (termU3 L Y n) :=
    CascadeClasses.OffTube.neg
      (CascadeClasses.OffTube.add
        (CascadeClasses.OffTube.mul_right (CascadeClasses.OffTube.dd (hY _ hlt).1 _) _)
      (CascadeClasses.OffTube.mul_right (CascadeClasses.OffTube.dd (hY _ hlt).1 _) _))
  have hU4 : OffTube ℓ (termU4 L Y n) :=
    CascadeClasses.OffTube.mul_right (CascadeClasses.OffTube.fsum _ (fun i hi ↦
      CascadeClasses.OffTube.Js (hΨ i (Finset.mem_range.1 hi)) (hZq (n - 1 - i) (by omega)) L.p)) _
  have hU5 : OffTube ℓ (termU5 L Y n) :=
    CascadeClasses.OffTube.fsum _ (fun i hi ↦
      CascadeClasses.OffTube.brA (hΨ i (by have := Finset.mem_range.1 hi; omega)) _)
  have hSω : OffTube ℓ (Somega L Y n) :=
    CascadeClasses.OffTube.add
        (CascadeClasses.OffTube.add
          (CascadeClasses.OffTube.add (CascadeClasses.OffTube.add hU1 hU2) hU3) hU4) hU5
  exact ⟨CascadeClasses.OffTube.add (CascadeClasses.OffTube.add hT1 hT2) hT3,
      CascadeClasses.OffTube.mul_right hSω _⟩

/-- A solution of the forced system whose forcings vanish for `|a| > ℓ` vanishes there. -/
private theorem offA_lv_level {D : Frame} {L : LayerCoeffs} {ah bh : ℝ → ℝ}
    (hah : ContDiffOn ℝ ∞ ah D.cdom) (hbh : ContDiffOn ℝ ∞ bh D.cdom) {Y : ℕ → LevelPair} {n : ℕ}
    (h : SolvesForced D ah bh (fPair L Y n) (yPair Y n)) (hθ : OffTube D.ell (fTheta L Y n))
    (hω : OffTube D.ell (fOmega L Y n)) : OffTube D.ell (lvV Y n) ∧ OffTube D.ell (lvW Y n) := by
  have hA : ContinuousOn (fun t ↦ ampOp (ah t) (bh t)) D.cdom := by
    rw [AmpOpBridge.lem_5_3_br_ampOp_fun_eq]
    exact (Framework.Cascade.contDiffOn_ampMatrix hah hbh).continuousOn
  have main : ∀ x : P3, D.ell < ‖x.2.2‖ → yPair Y n x = 0 := by
    intro x hx
    rcases le_or_gt x.1 D.tin with hle | hlt
    · exact h.planted x hle
    rcases le_or_gt D.Tstar x.1 with hge | hltT
    · exact h.off x hge
    have hb : x.1 < D.Tstar := hltT
    have hsub : Icc D.tin x.1 ⊆ D.cdom :=
      fun t ht ↦ ⟨D.t0_lt_tin.trans_le ht.1, ht.2.trans_lt hltT⟩
    have hg0 : ∀ t ∈ Icc D.tin x.1, fPair L Y n (t, x.2) = 0 := by
      intro t _
      change fTheta L Y n (t, x.2) • e 0 + fOmega L Y n (t, x.2) • e 1 = 0
      rw [hθ (t, x.2) hx, hω (t, x.2) hx, zero_smul, zero_smul, add_zero]
    have hz' : ∀ t ∈ Icc D.tin x.1, HasDerivAt (fun τ ↦ yPair Y n (τ, x.2))
        (ampOp (ah t) (bh t) (yPair Y n (t, x.2)) + fPair L Y n (t, x.2)) t :=
      fun t ht ↦ h.ode x.2.1 x.2.2 t (hsub ht)
    have hw' : ∀ t ∈ Icc D.tin x.1, HasDerivAt (fun _ : ℝ ↦ (0 : R2))
        (ampOp (ah t) (bh t) 0 + fPair L Y n (t, x.2)) t := by
      intro t ht
      rw [hg0 t ht, map_zero, add_zero]
      exact hasDerivAt_const t 0
    have heq := Framework.Cascade.amp_unique hA hb (fun t ↦ fPair L Y n (t, x.2))
      (fun t ht ↦ (hz' t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hw' t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hz' t (Ico_subset_Icc_self ht)) (fun t ht ↦ hw' t (Ico_subset_Icc_self ht))
      (by exact h.planted _ le_rfl)
    exact heq ⟨hlt.le, le_rfl⟩
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have := congrArg (fun v : R2 ↦ v 0) (main x hx); simpa [yPair, e] using this
  · have := congrArg (fun v : R2 ↦ v 1) (main x hx); simpa [yPair, e] using this

/-- The level zero shape `P(t) F(s) f(a / ℓ)` vanishes for `|a| > ℓ` when `f` vanishes outside the
unit ball. -/
theorem offA_lv_prod_off (D : Frame) {f : R2 → ℝ} (hf : ∀ a : R2, 1 < ‖a‖ → f a = 0) (P F : ℝ → ℝ) :
    OffTube D.ell (fun z : P3 ↦ P z.1 * F z.2.1 * gLift D.ell f z) := by
  intro z hz
  have hg : gLift D.ell f z = 0 := by
    apply hf
    change 1 < ‖D.ell⁻¹ • z.2.2‖
    rw [norm_smul, norm_inv, Real.norm_of_nonneg D.ell_pos.le, lt_inv_mul_iff₀ D.ell_pos]
    simpa using hz
  simp [hg]

/-- If level zero vanishes for `|a| > ℓ` and the levels up to `J` solve their forced systems, all of
them vanish for `|a| > ℓ`. -/
theorem offA_lv_levels {D : Frame} {L : LayerCoeffs} {ah bh : ℝ → ℝ}
    (hah : ContDiffOn ℝ ∞ ah D.cdom) (hbh : ContDiffOn ℝ ∞ bh D.cdom) {Y : ℕ → LevelPair} {J : ℕ}
    (h0 : OffTube D.ell (lvV Y 0) ∧ OffTube D.ell (lvW Y 0))
    (hsol : ∀ n : ℕ, 1 ≤ n → n ≤ J → SolvesForced D ah bh (fPair L Y n) (yPair Y n)) :
    ∀ n, n ≤ J → OffTube D.ell (lvV Y n) ∧ OffTube D.ell (lvW Y n) := by
  have key : ∀ N : ℕ, ∀ n, n < N → n ≤ J → OffTube D.ell (lvV Y n) ∧ OffTube D.ell (lvW Y n) := by
    intro N
    induction N with
    | zero => intro n hn; exact absurd hn (Nat.not_lt_zero n)
    | succ N ih =>
      intro n hn hJ
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact h0
      · obtain ⟨hSθ, hSωt⟩ := offA_lv_sources L hpos (fun j hj ↦ ih j (by omega) (by omega))
        exact offA_lv_level hah hbh (hsol n hpos hJ)
            (CascadeClasses.OffTube.neg (CascadeClasses.OffTube.Pne hSθ))
          (CascadeClasses.OffTube.neg
            (CascadeClasses.OffTube.sAnti (CascadeClasses.OffTube.Pne hSωt)))
  exact fun n hJ ↦ key (n + 1) n (Nat.lt_succ_self n) hJ

/-- If level zero vanishes before planting and the levels up to `J` solve their forced systems, all
of them vanish before planting. -/
theorem earlyT_lv_levels {D : Frame} {L : LayerCoeffs} {ah bh : ℝ → ℝ} {Y : ℕ → LevelPair} {J : ℕ}
    (h0 : Early D.tin (lvV Y 0) ∧ Early D.tin (lvW Y 0))
    (hsol : ∀ n : ℕ, 1 ≤ n → n ≤ J → SolvesForced D ah bh (fPair L Y n) (yPair Y n)) :
    ∀ n, n ≤ J → Early D.tin (lvV Y n) ∧ Early D.tin (lvW Y n) := by
  intro n hn
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact h0
  · refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · have := congrArg (fun v : R2 ↦ v 0) ((hsol n hpos hn).planted z hz)
      simpa [yPair, e] using this
    · have := congrArg (fun v : R2 ↦ v 1) ((hsol n hpos hn).planted z hz)
      simpa [yPair, e] using this

/-- The product `P(t) F(s) g` vanishes before planting when `P` does. -/
theorem earlyT_prod {tin : ℝ} {P : ℝ → ℝ} (hP : ∀ t : ℝ, t ≤ tin → P t = 0) (F : ℝ → ℝ)
    (g : P3 → ℝ) : Early tin (fun z : P3 ↦ P z.1 * F z.2.1 * g z) :=
  fun z hz ↦ by simp [hP z.1 hz]

end Levels

section Gluing

/-- The lift of a function smooth on `t0 < t < T` that vanishes before `tin > t0` is smooth on
`t < T` in space and time, for smooth `ζ` and `Minv`. -/
theorem contDiffOn_natural_of_early {Φ : ℝ × ℝ × R2 → ℝ} {t0 tin T : ℝ} (h0 : t0 < tin)
    (hΦ : ContDiffOn ℝ ∞ Φ {z : ℝ × ℝ × R2 | t0 < z.1 ∧ z.1 < T}) (hearly : Early tin Φ)
    {N : ℝ} {ζ : ℝ → R2} {Minv : ℝ → Mat2} (hζ : ContDiffOn ℝ ∞ ζ (Ioo t0 T))
    (hMinv : ContDiffOn ℝ ∞ Minv (Ioo t0 T)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ natural N ζ Minv Φ (z.1, z.2))
      (Iio T ×ˢ (univ : Set R2)) := by
  intro z hz
  have hzT : z.1 < T := hz.1
  rcases lt_or_ge z.1 tin with hlt | hge
  · have hU : IsOpen {w : ℝ × R2 | w.1 < tin} := isOpen_lt continuous_fst continuous_const
    have hev : (fun w : ℝ × R2 ↦ natural N ζ Minv Φ (w.1, w.2)) =ᶠ[𝓝[Iio T ×ˢ univ] z]
        fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hlt))
        (fun w hw ↦ hearly _ (le_of_lt hw))
    exact (contDiffWithinAt_const (𝕜 := ℝ) (c := (0 : ℝ))).congr_of_eventuallyEq hev
      (hearly _ hlt.le)
  · have hslab : IsOpen {w : ℝ × R2 | t0 < w.1 ∧ w.1 < T} :=
      (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
    have hzs : z ∈ {w : ℝ × R2 | t0 < w.1 ∧ w.1 < T} := ⟨h0.trans_le hge, hzT⟩
    have hfst : ContDiffOn ℝ ∞ (fun w : ℝ × R2 ↦ w.1) {w : ℝ × R2 | t0 < w.1 ∧ w.1 < T} :=
      contDiff_fst.contDiffOn
    have hmaps : MapsTo (fun w : ℝ × R2 ↦ w.1) {w : ℝ × R2 | t0 < w.1 ∧ w.1 < T} (Ioo t0 T) :=
      fun w hw ↦ hw
    have hζ' : ContDiffOn ℝ ∞ (fun w : ℝ × R2 ↦ ζ w.1) {w : ℝ × R2 | t0 < w.1 ∧ w.1 < T} :=
      hζ.comp hfst hmaps
    have hM' : ContDiffOn ℝ ∞ (fun w : ℝ × R2 ↦ Minv w.1) {w : ℝ × R2 | t0 < w.1 ∧ w.1 < T} :=
      hMinv.comp hfst hmaps
    have hs : ContDiffOn ℝ ∞ (fun w : ℝ × R2 ↦ N * inner ℝ (ζ w.1) w.2)
        {w : ℝ × R2 | t0 < w.1 ∧ w.1 < T} :=
      contDiffOn_const.mul (hζ'.inner ℝ contDiff_snd.contDiffOn)
    have ha : ContDiffOn ℝ ∞ (fun w : ℝ × R2 ↦ Minv w.1 w.2) {w : ℝ × R2 | t0 < w.1 ∧ w.1 < T} :=
      hM'.clm_apply contDiff_snd.contDiffOn
    have hinner : ContDiffOn ℝ ∞ (fun w : ℝ × R2 ↦ ((w.1, N * inner ℝ (ζ w.1) w.2, Minv w.1 w.2) :
        ℝ × ℝ × R2)) {w : ℝ × R2 | t0 < w.1 ∧ w.1 < T} :=
      hfst.prodMk (hs.prodMk ha)
    have hmaps2 : MapsTo (fun w : ℝ × R2 ↦ ((w.1, N * inner ℝ (ζ w.1) w.2, Minv w.1 w.2) :
        ℝ × ℝ × R2)) {w : ℝ × R2 | t0 < w.1 ∧ w.1 < T} {z : ℝ × ℝ × R2 | t0 < z.1 ∧ z.1 < T} :=
      fun w hw ↦ hw
    have hcomp := (hΦ.comp hinner hmaps2).contDiffAt (hslab.mem_nhds hzs)
    exact hcomp.contDiffWithinAt

end Gluing

section Congr

/-- Lifts of functions that vanish before planting and agree after it, with covectors and inverse
flow maps that agree after planting, agree before `T`. -/
theorem natural_congr_of_early {Φ Φ' : ℝ × ℝ × R2 → ℝ} {N : ℝ} {ζ ζ' : ℝ → R2}
    {Minv Minv' : ℝ → Mat2} {tin T : ℝ} (hΦ : Early tin Φ) (hΦ' : Early tin Φ')
    (hζ : ∀ t ∈ Ico tin T, ζ t = ζ' t) (hM : ∀ t ∈ Ico tin T, Minv t = Minv' t)
    (hΦΦ : ∀ z : ℝ × ℝ × R2, tin ≤ z.1 → z.1 < T → Φ z = Φ' z) {t : ℝ} (ht : t < T) (x : R2) :
    natural N ζ Minv Φ (t, x) = natural N ζ' Minv' Φ' (t, x) := by
  rcases lt_or_ge t tin with hlt | hge
  · change Φ (t, _, _) = Φ' (t, _, _)
    rw [hΦ _ hlt.le, hΦ' _ hlt.le]
  · change Φ (t, N * inner ℝ (ζ t) x, Minv t x) = Φ' (t, N * inner ℝ (ζ' t) x, Minv' t x)
    rw [hζ t ⟨hge, ht⟩, hM t ⟨hge, ht⟩]
    exact hΦΦ _ hge ht

/-- The temperature residual of functions that vanish before planting does not change when the flow
maps are changed before planting. -/
theorem Etheta_congr_of_early {V Ψ : ℝ × ℝ × R2 → ℝ} {tin T : ℝ} (hV : Early tin V)
    (hΨ : Early tin Ψ) (N : ℝ) {M M' Minv Minv' : ℝ → Mat2} (hM : ∀ t ∈ Ico tin T, M t = M' t)
    (hMinv : ∀ t ∈ Ico tin T, Minv t = Minv' t) (p : R2) (G : ℝ → R2) :
    ∀ z : ℝ × ℝ × R2, z.1 < T →
      Planar.Etheta N M Minv p G V Ψ z = Planar.Etheta N M' Minv' p G V Ψ z := by
  intro z hz
  rcases lt_or_ge z.1 tin with hlt | hge
  · rw [earlyT_Etheta hV hΨ N M Minv p G z hlt.le, earlyT_Etheta hV hΨ N M' Minv' p G z hlt.le]
  · change dT V z + N * inner ℝ (Mat2.perp (covec (Minv z.1) p)) (G z.1) * dS Ψ z
        + (-(dA 1 Ψ z) * (gTilde (M z.1) (G z.1)) 0 + dA 0 Ψ z * (gTilde (M z.1) (G z.1)) 1)
        + brN N p Ψ V z
      = dT V z + N * inner ℝ (Mat2.perp (covec (Minv' z.1) p)) (G z.1) * dS Ψ z
        + (-(dA 1 Ψ z) * (gTilde (M' z.1) (G z.1)) 0 + dA 0 Ψ z * (gTilde (M' z.1) (G z.1)) 1)
        + brN N p Ψ V z
    rw [hM z.1 ⟨hge, hz⟩, hMinv z.1 ⟨hge, hz⟩]

/-- The Laplacian in natural coordinates of a function that vanishes before planting does not change
when `Minv` is changed before planting. -/
private theorem DeltaNMAt_congr_of_early {Ψ : ℝ × ℝ × R2 → ℝ} {tin T : ℝ} (hΨ : Early tin Ψ) (N : ℝ)
    {Minv Minv' : ℝ → Mat2} (hMinv : ∀ t ∈ Ico tin T, Minv t = Minv' t) (p : R2) :
    EqOn (fun z ↦ DeltaNMAt N (Minv z.1) p Ψ z) (fun z ↦ DeltaNMAt N (Minv' z.1) p Ψ z)
      {z : ℝ × ℝ × R2 | z.1 < T} := by
  intro z hz
  rcases lt_or_ge z.1 tin with hlt | hge
  · exact (LayerResidualEarly.early_DeltaNMAt hΨ N Minv p z hlt.le).trans
      (LayerResidualEarly.early_DeltaNMAt hΨ N Minv' p z hlt.le).symm
  · change DeltaNMAt N (Minv z.1) p Ψ z = DeltaNMAt N (Minv' z.1) p Ψ z
    rw [hMinv z.1 ⟨hge, hz⟩]

/-- The vorticity residual of functions that vanish before planting does not change when `Minv` is
changed before planting. -/
theorem Eomega_congr_of_early {V Ψ : ℝ × ℝ × R2 → ℝ} {tin T : ℝ} (hV : Early tin V)
    (hΨ : Early tin Ψ) (N : ℝ) {Minv Minv' : ℝ → Mat2}
    (hMinv : ∀ t ∈ Ico tin T, Minv t = Minv' t) (p : R2) :
    ∀ z : ℝ × ℝ × R2, z.1 < T → Planar.Eomega N Minv p V Ψ z = Planar.Eomega N Minv' p V Ψ z := by
  intro z hz
  rcases lt_or_ge z.1 tin with hlt | hge
  · rw [LayerResidualEarly.Eomega_early hV hΨ N Minv p z hlt.le,
        LayerResidualEarly.Eomega_early hV hΨ N Minv' p z hlt.le]
  have hG := DeltaNMAt_congr_of_early hΨ N hMinv p
  have hdd : ∀ v : ℝ × ℝ × R2, dd v (fun ζ' ↦ DeltaNMAt N (Minv ζ'.1) p Ψ ζ') z
      = dd v (fun ζ' ↦ DeltaNMAt N (Minv' ζ'.1) p Ψ ζ') z := fun v ↦
    CascadeClasses.dd_congr (CascIOwnedGlueAux.casc_i_own_g_isOpen_early3 T) hG v hz
  have hdT : dT (fun ζ' ↦ DeltaNMAt N (Minv ζ'.1) p Ψ ζ') z
      = dT (fun ζ' ↦ DeltaNMAt N (Minv' ζ'.1) p Ψ ζ') z := hdd CascadeClasses.Ltr.t.vec
  have hbrN : brN N p Ψ (fun ζ' ↦ DeltaNMAt N (Minv ζ'.1) p Ψ ζ') z
      = brN N p Ψ (fun ζ' ↦ DeltaNMAt N (Minv' ζ'.1) p Ψ ζ') z := by
    simp only [brN, Js, brA, dperp, hdd]
  unfold Planar.Eomega
  rw [hdT, hbrN, hMinv z.1 ⟨hge, hz⟩]

/-- A function that agrees for `t < T` with one smooth on `t < T` is smooth on `[0, T) × ℝ²`. -/
theorem contDiffOn_Ico_of_congr {f g : ℝ × R2 → ℝ} {T : ℝ}
    (hg : ContDiffOn ℝ ∞ g (Iio T ×ˢ (univ : Set R2)))
    (hfg : ∀ t, t < T → ∀ x, f (t, x) = g (t, x)) :
    ContDiffOn ℝ ∞ f (Ico 0 T ×ˢ (univ : Set R2)) :=
  (hg.mono (prod_mono Ico_subset_Iio_self le_rfl)).congr fun z hz ↦ hfg z.1 hz.1.2 z.2

end Congr

end AffineCore.Construction.Cascade.CascadeIForcesAux
