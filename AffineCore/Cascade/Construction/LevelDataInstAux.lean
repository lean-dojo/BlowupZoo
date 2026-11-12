/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Hypotheses
import AffineCore.Cascade.Construction.LevelDataOfAux
public import AffineCore.Cascade.Construction.Decomp
public import AffineCore.Cascade.Construction.Lem53BridgeAux
import AffineCore.Cascade.Construction.Prop51cAux

/-!
# The coefficient bounds of a layer for its level data

The level data of layer `m` need time class bounds on the layer coefficients and derivative bounds
on the amplitude matrix. `coeff_bundle_at` and `coeff_bundle_of_layer` derive the first from the
gauge control in hypothesis `H2` (with `kinv` through Lemma 5.2 (f)), `acoef_budget_at` and
`acoef_budget_of_layer` the second, and `propBound_of_layer` reads the propagator bound off `H4`.
The rest are small facts: the amplitude matrix is the readout's `calA` on the window, the amplitude
scale bound, and the unit weight propagator bounds.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.LevelDataInstAux

open AffineCore.Framework.Cascade AffineCore.CascadeClasses
open AffineCore.Construction.Cascade.LevelDataOfAux
open AffineCore.Construction.Cascade.Decomp

/-- The time class bounds of the coefficients `fieldsOf L` up to order `R`: `kinv` with the
amplitude from Lemma 5.2 (f), `cp`, `Cm` and `e1t` with `Cbar r * piL`, and `Gt` with
`Cbar r * piL²`, from the gauge control of the readout quantities they agree with on the window. -/
theorem coeff_bundle_at (h52f : AffineCore.Cascade.ClassAlgebraStatement) (W : LemmaSWindows)
    (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (R : ℕ) (Cb : ℕ → ℝ)
    (Sc : Scales) (L : AffineCore.Cascade.LayerCoeffs) (Minv : ℝ → Mat2) (U : UniversalData)
    (htin : Sc.tin = S.tIn m) (hT : Sc.Tstar = S.Tstar) (hpi : Sc.piL = gaugePi P N1 m)
    (hCb : ∀ r b, b ≤ r → Cb b ≤ U.Cbar r)
    (hkap : ContDiffOn ℝ ∞ L.kap Sc.toFrame.cdom)
    (hcp : ∀ j, ContDiffOn ℝ ∞ (L.cp j) Sc.toFrame.cdom)
    (hCm : ∀ j l, ContDiffOn ℝ ∞ (L.Cm j l) Sc.toFrame.cdom)
    (hGt : ∀ j, ContDiffOn ℝ ∞ (L.Gt j) Sc.toFrame.cdom)
    (he1 : ∀ j, ContDiffOn ℝ ∞ (L.e1t j) Sc.toFrame.cdom)
    (hone : ∀ t ∈ Sc.toFrame.cdom, L.kap t * L.kinv t = 1)
    (hkapI : ∀ t ∈ Sc.toFrame.I, L.kap t = ‖S.zeta m t‖ ^ 2)
    (hcpI : ∀ t ∈ Sc.toFrame.I, ∀ j, L.cp j t = (TwoScale.metricC (Minv t) L.p) j)
    (hCmI : ∀ t ∈ Sc.toFrame.I, ∀ j l, L.Cm j l t =
      (TwoScale.metricC (Minv t) (BoussinesqBlowup.e l)) j)
    (hGtI : ∀ t ∈ Sc.toFrame.I, ∀ j, L.Gt j t = (TwoScale.gTilde (S.M m t) (S.Gbelow P N1 k m t)) j)
    (he1I : ∀ t ∈ Sc.toFrame.I, ∀ j, L.e1t j t = (TwoScale.eTilde (Minv t) 0) j)
    (hp : L.p = S.p m) (hMinv : ∀ t ∈ Sc.toFrame.I, Minv t = S.Minv m t)
    (bG : Ladders.IsPiControlled Cb R (S.tIn m) S.Tstar (Cascade.gTil P N1 k S m)
      (gaugePi P N1 m ^ 2) (gaugePi P N1 m))
    (bM : Ladders.IsPiControlled Cb R (S.tIn m) S.Tstar (Cascade.metric S m)
      (gaugePi P N1 m) (gaugePi P N1 m))
    (bP : Ladders.IsPiControlled Cb R (S.tIn m) S.Tstar (Cascade.metricP S m)
      (gaugePi P N1 m) (gaugePi P N1 m))
    (bE : Ladders.IsPiControlled Cb R (S.tIn m) S.Tstar (Cascade.eOneTilde S m)
      (gaugePi P N1 m) (gaugePi P N1 m))
    (bK : Ladders.IsPiControlled Cb R (S.tIn m) S.Tstar (Cascade.kap S m)
      (W.zetaHi ^ 2) (gaugePi P N1 m))
    (hH2z : Cascade.CascadeHypH2Zeta W S m) (hz : 0 < W.zetaLo) :
    (∀ r, r ≤ R →
      TMem Sc.toFrame (fun _ ↦ 1)
        (AffineCore.Cascade.kapRec (W.zetaLo ^ 2)⁻¹ (W.zetaHi ^ 2) U.Cbar r) r
        (fieldsOf L).kinv) ∧
    (∀ r, r ≤ R → ∀ j, TMem Sc.toFrame (fun _ ↦ 1) (U.Cbar r * Sc.piL) r ((fieldsOf L).cp j)) ∧
    (∀ r, r ≤ R → ∀ j l,
      TMem Sc.toFrame (fun _ ↦ 1) (U.Cbar r * Sc.piL) r ((fieldsOf L).Cm j l)) ∧
    (∀ r, r ≤ R → ∀ j,
      TMem Sc.toFrame (fun _ ↦ 1) (U.Cbar r * Sc.piL ^ 2) r ((fieldsOf L).Gt j)) ∧
    (∀ r, r ≤ R → ∀ j, TMem Sc.toFrame (fun _ ↦ 1) (U.Cbar r * Sc.piL) r ((fieldsOf L).e1t j)) := by
  have hI : Sc.toFrame.I = S.Iwin m := by
    change Ico Sc.tin Sc.Tstar = Ico (S.tIn m) S.Tstar; rw [htin, hT]
  have bG := bG; have bM := bM; have bP := bP; have bE := bE; have bK := bK
  rw [← htin, ← hT, ← hpi] at bG bM bP bE bK
  refine ldo_coeff_bundle h52f (fieldsOf L) (kap := L.kap) (fK := Cascade.kap S m)
    (fP := Cascade.metricP S m) (fG := Cascade.gTil P N1 k S m) (fE := Cascade.eOneTilde S m)
    (fM := fun t ↦ (Cascade.metric S m t : Mat2)) hz (sq_nonneg _) U.one_le_Cbar
    (fun r b hb _ ↦ hCb r b hb) hkap hcp hCm hGt he1 hone ?_ ?_ ?_ ?_ ?_ ?_ bK bP bM bG bE
  · intro t ht
    rw [hkapI t ht]
    have h := (hH2z t (hI ▸ ht)).1
    exact pow_le_pow_left₀ hz.le h 2
  · intro t ht; exact hkapI t ht
  · intro j t ht
    change L.cp j t = _
    rw [hcpI t ht j, hMinv t ht, hp]; rfl
  · intro j l t ht
    change L.Cm j l t = _
    rw [hCmI t ht j l, hMinv t ht]; rfl
  · intro j t ht
    change L.Gt j t = _
    rw [hGtI t ht j]; rfl
  · intro j t ht
    change L.e1t j t = _
    rw [he1I t ht j, hMinv t ht]; rfl

/-- `coeff_bundle_at` at the order `rStar k m` of layer `m`, with the gauge control taken from the
cascade hypothesis `H2`. -/
theorem coeff_bundle_of_layer (h52f : AffineCore.Cascade.ClassAlgebraStatement) (W : LemmaSWindows)
    (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (Cb : ℕ → ℝ)
    (Sc : Scales) (L : AffineCore.Cascade.LayerCoeffs) (Minv : ℝ → Mat2) (U : UniversalData)
    (htin : Sc.tin = S.tIn m) (hT : Sc.Tstar = S.Tstar) (hpi : Sc.piL = gaugePi P N1 m)
    (hCb : ∀ r b, b ≤ r → Cb b ≤ U.Cbar r)
    (hkap : ContDiffOn ℝ ∞ L.kap Sc.toFrame.cdom)
    (hcp : ∀ j, ContDiffOn ℝ ∞ (L.cp j) Sc.toFrame.cdom)
    (hCm : ∀ j l, ContDiffOn ℝ ∞ (L.Cm j l) Sc.toFrame.cdom)
    (hGt : ∀ j, ContDiffOn ℝ ∞ (L.Gt j) Sc.toFrame.cdom)
    (he1 : ∀ j, ContDiffOn ℝ ∞ (L.e1t j) Sc.toFrame.cdom)
    (hone : ∀ t ∈ Sc.toFrame.cdom, L.kap t * L.kinv t = 1)
    (hkapI : ∀ t ∈ Sc.toFrame.I, L.kap t = ‖S.zeta m t‖ ^ 2)
    (hcpI : ∀ t ∈ Sc.toFrame.I, ∀ j, L.cp j t = (TwoScale.metricC (Minv t) L.p) j)
    (hCmI : ∀ t ∈ Sc.toFrame.I, ∀ j l, L.Cm j l t =
      (TwoScale.metricC (Minv t) (BoussinesqBlowup.e l)) j)
    (hGtI : ∀ t ∈ Sc.toFrame.I, ∀ j, L.Gt j t = (TwoScale.gTilde (S.M m t) (S.Gbelow P N1 k m t)) j)
    (he1I : ∀ t ∈ Sc.toFrame.I, ∀ j, L.e1t j t = (TwoScale.eTilde (Minv t) 0) j)
    (hp : L.p = S.p m) (hMinv : ∀ t ∈ Sc.toFrame.I, Minv t = S.Minv m t)
    (hH2c : Cascade.CascadeHypH2Coeff W P N1 k S m Cb) (hH2z : Cascade.CascadeHypH2Zeta W S m)
    (hz : 0 < W.zetaLo) :
    (∀ r, r ≤ Cascade.rStar k m →
      TMem Sc.toFrame (fun _ ↦ 1)
        (AffineCore.Cascade.kapRec (W.zetaLo ^ 2)⁻¹ (W.zetaHi ^ 2) U.Cbar r) r
        (fieldsOf L).kinv) ∧
    (∀ r, r ≤ Cascade.rStar k m →
      ∀ j, TMem Sc.toFrame (fun _ ↦ 1) (U.Cbar r * Sc.piL) r ((fieldsOf L).cp j)) ∧
    (∀ r, r ≤ Cascade.rStar k m → ∀ j l,
      TMem Sc.toFrame (fun _ ↦ 1) (U.Cbar r * Sc.piL) r ((fieldsOf L).Cm j l)) ∧
    (∀ r, r ≤ Cascade.rStar k m → ∀ j,
      TMem Sc.toFrame (fun _ ↦ 1) (U.Cbar r * Sc.piL ^ 2) r ((fieldsOf L).Gt j)) ∧
    (∀ r, r ≤ Cascade.rStar k m →
      ∀ j, TMem Sc.toFrame (fun _ ↦ 1) (U.Cbar r * Sc.piL) r ((fieldsOf L).e1t j)) :=
  coeff_bundle_at h52f W P N1 k S m (Cascade.rStar k m) Cb Sc L Minv U htin hT hpi hCb
    hkap hcp hCm hGt
    he1 hone hkapI hcpI hCmI hGtI he1I hp hMinv hH2c.1 hH2c.2.1 hH2c.2.2.1 hH2c.2.2.2.1
    hH2c.2.2.2.2.1 hH2z hz

/-- Gauge control of `aHat` and `bhat` up to order `R` bounds their `j`-th derivatives within the
window by `cbar j piL^(j+1)`. -/
theorem acoef_budget_at (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) (R : ℕ) (cj : ℕ → ℝ) (Sc : Scales) (U : UniversalData)
    (htin : Sc.tin = S.tIn m) (hT : Sc.Tstar = S.Tstar) (hpi : Sc.piL = gaugePi P N1 m)
    (hcj : ∀ j, cj j ≤ U.cbar j)
    (ha : Ladders.IsPiControlled cj R (S.tIn m) S.Tstar (Cascade.aHat P N1 k S m) (gaugePi P N1 m)
      (gaugePi P N1 m))
    (hb : Ladders.IsPiControlled cj R (S.tIn m) S.Tstar (S.bhat m)
      (gaugePi P N1 m) (gaugePi P N1 m)) :
    (∀ j ≤ R, ∀ t ∈ Sc.toFrame.I,
      ‖iteratedDerivWithin j (Cascade.aHat P N1 k S m) Sc.toFrame.I t‖ ≤
        U.cbar j * Sc.piL ^ j * Sc.piL) ∧
    (∀ j ≤ R, ∀ t ∈ Sc.toFrame.I,
      ‖iteratedDerivWithin j (S.bhat m) Sc.toFrame.I t‖ ≤ U.cbar j * Sc.piL ^ j * Sc.piL) := by
  have ha := ha; have hb := hb
  rw [← htin, ← hT, ← hpi] at ha hb
  have hpi0 : 0 ≤ Sc.piL := Sc.piL_pos.le
  refine ⟨fun j hj t ht ↦ ?_, fun j hj t ht ↦ ?_⟩
  · exact (ha.2 j hj t ht).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hcj j)
      (pow_nonneg hpi0 _)) hpi0)
  · exact (hb.2 j hj t ht).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hcj j)
      (pow_nonneg hpi0 _)) hpi0)

/-- `acoef_budget_at` at the order `rStar k m`, with the gauge control from `H2`. -/
theorem acoef_budget_of_layer (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) (cj : ℕ → ℝ) (Sc : Scales) (U : UniversalData)
    (htin : Sc.tin = S.tIn m) (hT : Sc.Tstar = S.Tstar) (hpi : Sc.piL = gaugePi P N1 m)
    (hcj : ∀ j, cj j ≤ U.cbar j) (hH2A : Cascade.CascadeHypH2A P N1 k S m cj) :
    (∀ j ≤ Cascade.rStar k m, ∀ t ∈ Sc.toFrame.I,
      ‖iteratedDerivWithin j (Cascade.aHat P N1 k S m) Sc.toFrame.I t‖ ≤
        U.cbar j * Sc.piL ^ j * Sc.piL) ∧
    (∀ j ≤ Cascade.rStar k m, ∀ t ∈ Sc.toFrame.I,
      ‖iteratedDerivWithin j (S.bhat m) Sc.toFrame.I t‖ ≤ U.cbar j * Sc.piL ^ j * Sc.piL) :=
  acoef_budget_at P N1 k S m (Cascade.rStar k m) cj Sc U htin hT hpi hcj hH2A.2.1 hH2A.2.2.1

/-- On a set where `ah = aHat` and `bh = bhat`, the amplitude matrix `ampMatrix ah bh` is the
readout's `calA`. -/
theorem ampMatrix_eq_calA (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    {I : Set ℝ} {ah bh : ℝ → ℝ} (ha : ∀ t ∈ I, ah t = Cascade.aHat P N1 k S m t)
    (hb : ∀ t ∈ I, bh t = S.bhat m t) :
    ∀ t ∈ I, ampMatrix ah bh t = (Cascade.calA P N1 k S m t : Mat2) := by
  intro t ht
  have e : Cascade.calA P N1 k S m t = Cascade.ampOp (Cascade.aHat P N1 k S m t) (S.bhat m t) := rfl
  rw [e, AmpOpBridge.lem_5_3_br_ampOp_eq, ampMatrix, ha t ht, hb t ht]

/-- `Ystar ≤ thetaStar` with `CTheta ≤ Ybr` gives `Ystar ≤ Ybr N^(-7/8)`. -/
theorem ystar_of_layer (P : DesignParams) (N1 : ℝ) (m : ℕ) {CTheta : ℝ} (Sc : Scales)
    (U : UniversalData) (hN : Sc.N = N P N1 m) (hY : Sc.Ystar ≤ thetaStar P N1 CTheta m)
    (hC : CTheta ≤ U.Ybr) : Sc.Ystar ≤ U.Ybr * Sc.N ^ (-(7 / 8 : ℝ)) := by
  have hpow : 0 ≤ Sc.N ^ (-(7 / 8 : ℝ)) := Real.rpow_nonneg (zero_le_one.trans Sc.one_lt_N.le) _
  refine hY.trans ?_
  rw [thetaStar, thetaStarExp, ← hN, show -(7 / 8 : ℝ) = -(7 / 8 : ℝ) from rfl]
  exact mul_le_mul_of_nonneg_right hC hpow

/-- Hypothesis `H4` bounds every propagator of a smooth matrix that equals `calA` on the window by
`CR wt t / wt τ`. -/
theorem propBound_of_layer (W : LemmaSWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) (Sc : CascadeClasses.Scales)
    (hSc : Cascade.IsLayerScales P N1 S m Sc) (hH4 : Cascade.CascadeHypH4Prop W P ε N1 k S m) :
    ∀ A : ℝ → Mat2, ContDiffOn ℝ ∞ A Sc.toFrame.cdom →
      (∀ t ∈ Sc.toFrame.I, A t = (Cascade.calA P N1 k S m t : Mat2)) →
      ∀ R : ℝ → ℝ → Mat2, PrePropagator Sc.toFrame A R →
        ∀ τ ∈ Sc.toFrame.I, ∀ t ∈ Sc.toFrame.I, τ ≤ t →
          ‖R t τ‖ ≤ Cascade.CRdef W ε * Sc.toFrame.wt t / Sc.toFrame.wt τ := by
  intro A hA hAI R hR τ hτ t ht hτt
  exact hH4 Sc hSc A hA hAI R (hR) τ hτ t ht hτt

/-- A propagator of a matrix bounded by `A0` on the window is at most `exp(A0 piL)` there. -/
private theorem propBound_unitWt {D : Frame} {A : ℝ → Mat2} {R : ℝ → ℝ → Mat2}
    (h : PrePropagator D A R) {A0 : ℝ} (hA0 : 0 ≤ A0) (hA : ∀ u ∈ D.I, ‖A u‖ ≤ A0) :
    ∀ τ ∈ D.I, ∀ t ∈ D.I, τ ≤ t → ‖R t τ‖ ≤ Real.exp (A0 * D.piL) := by
  intro τ hτ t ht hτt
  have hsubI : Icc τ t ⊆ D.I := fun u hu ↦ ⟨hτ.1.trans hu.1, hu.2.trans_lt ht.2⟩
  have hsub : Icc τ t ⊆ D.cdom := fun u hu ↦ D.I_subset_cdom (hsubI hu)
  have h1 := PropagatorEstimates.norm_le_exp h hsub (fun _ ↦ A0) continuousOn_const
    (fun u hu ↦ hA u (hsubI hu)) τ ⟨le_rfl, hτt⟩ t ⟨hτt, le_rfl⟩ hτt
  refine h1.trans (Real.exp_le_exp.2 ?_)
  rw [intervalIntegral.integral_const, smul_eq_mul]
  have hlen : t - τ ≤ D.piL := by linarith [D.length_le_piL, hτ.1, ht.2]
  nlinarith

/-- The same bound written with a unit weight, `exp(A0 piL) wt t / wt τ` with `wt = 1`. -/
theorem propBound_unitWt' {D : Frame} {A : ℝ → Mat2} {R : ℝ → ℝ → Mat2} (h : PrePropagator D A R)
    {A0 : ℝ} (hA0 : 0 ≤ A0) (hA : ∀ u ∈ D.I, ‖A u‖ ≤ A0) (hwt : ∀ t, D.wt t = 1) :
    ∀ τ ∈ D.I, ∀ t ∈ D.I, τ ≤ t → ‖R t τ‖ ≤ Real.exp (A0 * D.piL) * D.wt t / D.wt τ := by
  intro τ hτ t ht hτt
  rw [hwt t, hwt τ, mul_one, div_one]
  exact propBound_unitWt h hA0 hA τ hτ t ht hτt

/-- On the window the amplitude matrix of layer `m` has norm at most `piL`, by the bounds on `aHat`
and `bhat` in `H2`. -/
theorem ampMatrix_norm_le_of_layer (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) (cj : ℕ → ℝ) (Sc : Scales) (htin : Sc.tin = S.tIn m) (hT : Sc.Tstar = S.Tstar)
    (hpi : Sc.piL = gaugePi P N1 m) {ah bh : ℝ → ℝ}
    (ha : ∀ t ∈ Sc.toFrame.I, ah t = Cascade.aHat P N1 k S m t)
    (hb : ∀ t ∈ Sc.toFrame.I, bh t = S.bhat m t) (hH2A : Cascade.CascadeHypH2A P N1 k S m cj) :
    ∀ u ∈ Sc.toFrame.I, ‖ampMatrix ah bh u‖ ≤ Sc.piL := by
  have hI : Sc.toFrame.I = S.Iwin m := by
    change Ico Sc.tin Sc.Tstar = Ico (S.tIn m) S.Tstar; rw [htin, hT]
  intro u hu
  obtain ⟨h1, h2⟩ := hH2A.1 u (hI ▸ hu)
  rw [ampMatrix, ha u hu, hb u hu, hpi]
  exact (AmpOpBridge.lem_5_3_br_norm_antidiag_le_max _ _).trans (max_le h1 h2)

end AffineCore.Construction.Cascade.LevelDataInstAux
