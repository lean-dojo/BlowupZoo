/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Construction.LevelFamilyAux
public import AffineCore.Cascade.Construction.LevelDataInstAux
public import AffineCore.Cascade.Construction.LevelZeroInputsAux
public import AffineCore.Cascade.Construction.FamilyLeavesAux

/-!
# The level data of a layer from its hypotheses

`LayerHyps` gathers what the cascade knows about layer `m`: the scales, the shape of the profile `F`
and the bump `f`, the gauge control of `H2`, the propagator bound of `H4`, the derivative bounds of
the amplitude vector, the ramp, and the coefficients `L`, `ah`, `bh` with their values on the
window. From it, `dataOf` builds the level data of the layer, with the universal constants `U_of`,
the leaf constants `LC_of` and the geometry `geomOf` whose level zero pair is `V0of`, `W0of`.
`leaves_of` and `parityLeaves_of` give its leaves, and `levels_of`, `levelOK_of` and `parityOK_of`
identify a family solving the statement's forced systems with its levels and give their invariants
and parities.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade.LevelsOfLayerAux

open AffineCore AffineCore.Framework.Cascade AffineCore.CascadeClasses
    AffineCore.Construction.Cascade
open AffineCore.Construction.Cascade.LevelFamilyAux AffineCore.Construction.Cascade.LevelDataOfAux
open AffineCore.Construction.Cascade.LevelDataInstAux
    AffineCore.Construction.Cascade.LevelZeroInputsAux
open AffineCore.Construction.Cascade.UniversalOfAux AffineCore.Construction.Cascade.FamilyLeavesAux
open AffineCore.Construction.Cascade.Decomp

/-- The universal data of a layer: the constants of `universalOf` with the propagator constant
`CRdef W ε`, the lower bound `zetaLo²` for `kap` and the amplitude ratio `max CTheta 1`. -/
@[expose]
def universalOfLayer (W : LemmaSWindows) (P : DesignParams) (B : ProfileBounds) (hB : B.Holds P)
    (Cb Cprime cj CRc : ℕ → ℝ) (ε : ℝ) (hCR : 0 ≤ Cascade.CRdef W ε) (hz : 0 < W.zetaLo) :
      UniversalData :=
  universalOf P B hB Cb Cprime cj (Cascade.CRdef W ε) hCR CRc (W.zetaLo ^ 2) (pow_pos hz 2)
    (max W.CTheta 1)
    (le_max_right _ _)

/-- The hypotheses on layer `m` that the construction of its level data uses. -/
structure LayerHyps (W : LemmaSWindows) (P : DesignParams) (B : ProfileBounds)
    (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) (Cb Cprime cj : ℕ → ℝ) (Sc : CascadeClasses.Scales)
    (L : AffineCore.Cascade.LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ) : Prop where
  /-- The scales are those of layer `m`. -/
  hSc : Cascade.IsLayerScales P N1 S m Sc
  /-- The profile bounds hold for the design. -/
  hB : B.Holds P
  /-- The profile `F` is smooth. -/
  hF : ContDiff ℝ ∞ P.F
  /-- The profile `F` is odd. -/
  hFodd : ∀ s : ℝ, P.F (-s) = -P.F s
  /-- The profile `F` is `2π` periodic. -/
  hFper : Function.Periodic P.F (2 * π)
  /-- The bump `f` is smooth. -/
  hf : ContDiff ℝ ∞ P.fBump
  /-- The bump `f` is even. -/
  hfev : ∀ a : R2, P.fBump (-a) = P.fBump a
  /-- The bump `f` is 1 on the ball of radius `1/2`. -/
  hf1 : ∀ a : R2, ‖a‖ < 1 / 2 → P.fBump a = 1
  /-- The bump `f` vanishes outside the unit ball. -/
  hf0 : ∀ a : R2, 1 < ‖a‖ → P.fBump a = 0
  /-- Gauge control of the readout coefficients, from `H2`. -/
  hH2c : Cascade.CascadeHypH2Coeff W P N1 k S m Cb
  /-- The window `zetaLo ≤ |ζ_m| ≤ zetaHi`, from `H2`. -/
  hH2z : Cascade.CascadeHypH2Zeta W S m
  /-- Bounds and gauge control of the amplitude coefficients, from `H2`. -/
  hH2A : Cascade.CascadeHypH2A P N1 k S m cj
  /-- Gauge control of the ramp with constants `etaN`. -/
  hramp : Ladders.IsPiControlled B.etaN (Cascade.rStar k m) (S.tIn m) S.Tstar (S.ramp P N1 k m) 1
    (gaugePi P N1 m)
  /-- The propagator bound of `H4`. -/
  hH4p : Cascade.CascadeHypH4Prop W P ε N1 k S m
  /-- The amplitude vector is smooth on the window. -/
  hYsm : ContDiffOn ℝ ∞ (S.Ytop P N1 m) (S.Iwin m)
  /-- The derivative bounds `|∂_t^b Ytop| ≤ Cprime b Π^b |Ytop|` up to the order `rStar k m`. -/
  hYb : ∀ b : ℕ, b ≤ Cascade.rStar k m → ∀ t ∈ S.Iwin m,
    ‖iteratedDerivWithin b (S.Ytop P N1 m) (S.Iwin m) t‖ ≤
      Cprime b * gaugePi P N1 m ^ b * ‖S.Ytop P N1 m t‖
  /-- The amplitude scale is at most `thetaStar`. -/
  hY : Sc.Ystar ≤ thetaStar P N1 W.CTheta m
  /-- The ramp is smooth. -/
  hrampS : ContDiff ℝ ∞ (S.ramp P N1 k m)
  /-- The ramp vanishes up to planting. -/
  hramp0 : ∀ t : ℝ, t ≤ S.tIn m → S.ramp P N1 k m t = 0
  /-- `ramp · Θ` is smooth on `(0, T*)`. -/
  hPΘ : ContDiffOn ℝ ∞ (fun t ↦ S.ramp P N1 k m t * S.Theta m t) (Ioo 0 S.Tstar)
  /-- `ramp · OmegaHat` is smooth on `(0, T*)`. -/
  hPΩ : ContDiffOn ℝ ∞ (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) (Ioo 0 S.Tstar)
  /-- `zetaLo` is positive. -/
  hz : 0 < W.zetaLo
  /-- The propagator constant `CRdef W ε` is nonnegative. -/
  hCR : 0 ≤ Cascade.CRdef W ε

  /-- `kap` is smooth on the time domain. -/
  hkap : ContDiffOn ℝ ∞ L.kap Sc.toFrame.cdom
  /-- `kinv` is smooth on the time domain. -/
  hkinv : ContDiffOn ℝ ∞ L.kinv Sc.toFrame.cdom
  /-- The mixed coefficients are smooth on the time domain. -/
  hcp : ∀ j, ContDiffOn ℝ ∞ (L.cp j) Sc.toFrame.cdom
  /-- The metric coefficients are smooth on the time domain. -/
  hCm : ∀ j l, ContDiffOn ℝ ∞ (L.Cm j l) Sc.toFrame.cdom
  /-- The gradient coefficients are smooth on the time domain. -/
  hGt : ∀ j, ContDiffOn ℝ ∞ (L.Gt j) Sc.toFrame.cdom
  /-- The buoyancy coefficients are smooth on the time domain. -/
  he1 : ∀ j, ContDiffOn ℝ ∞ (L.e1t j) Sc.toFrame.cdom
  /-- `ah` is smooth on the time domain. -/
  hah : ContDiffOn ℝ ∞ ah Sc.toFrame.cdom
  /-- `bh` is smooth on the time domain. -/
  hbh : ContDiffOn ℝ ∞ bh Sc.toFrame.cdom
  /-- `kap · kinv = 1` on the time domain. -/
  hone : ∀ t ∈ Sc.toFrame.cdom, L.kap t * L.kinv t = 1

  /-- `kap = |ζ_m|²` on the window. -/
  hkapI : ∀ t ∈ Sc.toFrame.I, L.kap t = ‖S.zeta m t‖ ^ 2
  /-- The mixed coefficients are the metric applied to `p` on the window. -/
  hcpI : ∀ t ∈ Sc.toFrame.I, ∀ j, L.cp j t = (TwoScale.metricC (Minv t) L.p) j
  /-- The metric coefficients are the entries of the metric on the window. -/
  hCmI : ∀ t ∈ Sc.toFrame.I, ∀ j l, L.Cm j l t =
    (TwoScale.metricC (Minv t) (BoussinesqBlowup.e l)) j
  /-- The gradient coefficients are the transported gradient below on the window. -/
  hGtI : ∀ t ∈ Sc.toFrame.I, ∀ j, L.Gt j t = (TwoScale.gTilde (S.M m t) (S.Gbelow P N1 k m t)) j
  /-- The buoyancy coefficients are the transported unit vector on the window. -/
  he1I : ∀ t ∈ Sc.toFrame.I, ∀ j, L.e1t j t = (TwoScale.eTilde (Minv t) 0) j
  /-- The frequency of `L` is `N_m`. -/
  hN : L.N = N P N1 m
  /-- The scale of `L` is `σ_(m-1)`. -/
  hsig : L.sigma = S.sigma (m - 1)
  /-- The direction of `L` is `p_m`. -/
  hp : L.p = S.p m
  /-- `Minv` is the readout's inverse flow map on the window. -/
  hMinv : ∀ t ∈ Sc.toFrame.I, Minv t = S.Minv m t
  /-- `ah = aHat` on the window. -/
  haI : ∀ t ∈ Sc.toFrame.I, ah t = Cascade.aHat P N1 k S m t
  /-- `bh = bhat` on the window. -/
  hbI : ∀ t ∈ Sc.toFrame.I, bh t = S.bhat m t

/-- The temperature of level zero of layer `m`, `ramp(t) Θ(t) F(s) f(a / ℓ)`. -/
@[expose] def V0of (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (Sc : Scales) : P3 → ℝ :=
  fun z ↦ S.ramp P N1 k m z.1 * S.Theta m z.1 * P.F z.2.1 * P.fBump (Sc.ell⁻¹ • z.2.2)

/-- The vorticity of level zero of layer `m`, `ramp(t) OmegaHat(t) F(s) f(a / ℓ)`. -/
@[expose] def W0of (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (Sc : Scales) : P3 → ℝ :=
  fun z ↦ S.ramp P N1 k m z.1 * S.OmegaHat P N1 m z.1 * P.F z.2.1 * P.fBump (Sc.ell⁻¹ • z.2.2)

section Assembly

/-- The universal data of the layer under `LayerHyps`. -/
@[expose] def U_of {W : LemmaSWindows} {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj : ℕ → ℝ} {Sc : CascadeClasses.Scales}
    {L : AffineCore.Cascade.LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ}
    (CRc : ℕ → ℝ) (H : LayerHyps W P B ε N1 k S m Cb Cprime cj Sc L Minv ah bh) : UniversalData :=
  universalOfLayer W P B H.hB Cb Cprime cj CRc ε H.hCR H.hz

/-- The time class amplitudes of `kinv`, `kapRec (zetaLo²)⁻¹ zetaHi² Cbar`. -/
@[expose]
def kapOf {W : LemmaSWindows} {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj : ℕ → ℝ} {Sc : CascadeClasses.Scales}
    {L : AffineCore.Cascade.LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ}
    (CRc : ℕ → ℝ) (H : LayerHyps W P B ε N1 k S m Cb Cprime cj Sc L Minv ah bh) : ℕ → ℝ :=
  AffineCore.Cascade.kapRec (W.zetaLo ^ 2)⁻¹ (W.zetaHi ^ 2) (U_of CRc H).Cbar

/-- The amplitudes `kapOf` are nonnegative. -/
theorem kap_of_nonneg {W : LemmaSWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj : ℕ → ℝ} {Sc : CascadeClasses.Scales}
    {L : AffineCore.Cascade.LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ}
    (CRc : ℕ → ℝ) (H : LayerHyps W P B ε N1 k S m Cb Cprime cj Sc L Minv ah bh) :
    ∀ r, 0 ≤ kapOf CRc H r :=
  ldo_kapRec_nonneg (inv_nonneg.2 (sq_nonneg _)) (sq_nonneg _) (fun b ↦ (U_of CRc H).Cbar_nonneg b)

/-- The leaf constants of the layer, from `leafConstsOf` with `kapOf` and the universal data. -/
@[expose]
def LC_of {W : LemmaSWindows} {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj : ℕ → ℝ} {Sc : CascadeClasses.Scales}
    {L : AffineCore.Cascade.LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ}
    (CRc : ℕ → ℝ) (H : LayerHyps W P B ε N1 k S m Cb Cprime cj Sc L Minv ah bh) : LeafConsts :=
  FamilyLeavesAux.leafConstsOf (kapOf CRc H) (U_of CRc H).Cbar (U_of CRc H).Ybr
    (kap_of_nonneg CRc H)
    (fun r ↦ (U_of CRc H).Cbar_nonneg r) (U_of CRc H).Ybr_nonneg

/-- The level geometry of the layer, with the coefficients `fieldsOf L`, the amplitude matrix of
`ah`, `bh` and the level zero pair `V0of`, `W0of`. -/
@[expose]
def geomOf {W : LemmaSWindows} {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj : ℕ → ℝ} {Sc : CascadeClasses.Scales}
    {L : AffineCore.Cascade.LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ}
    (H : LayerHyps W P B ε N1 k S m Cb Cprime cj Sc L Minv ah bh) : LevelGeom :=
  ldoGeom Sc (fieldsOf L) ah bh (contDiffOn_ampMatrix H.hah H.hbh)
    (V0of P N1 k S m Sc) (W0of P N1 k S m Sc)

/-- The geometry of the layer satisfies the level data inputs at order `rStar k m`. -/
theorem inputs_of {W : LemmaSWindows} {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj : ℕ → ℝ} {Sc : CascadeClasses.Scales}
    {L : AffineCore.Cascade.LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ}
    (CRc : ℕ → ℝ) (H : LayerHyps W P B ε N1 k S m Cb Cprime cj Sc L Minv ah bh) :
    LevelDataInputs (geomOf H) (U_of CRc H) (Cascade.rStar k m) := by
  have hFr := H.hSc.1
  have ht0 : Sc.t0 = 0 := hFr.1
  have htin : Sc.tin = S.tIn m := hFr.2.1
  have hT : Sc.Tstar = S.Tstar := hFr.2.2.1
  have hpi : Sc.piL = gaugePi P N1 m := hFr.2.2.2.2.1
  have hwt : ∀ t : ℝ, Sc.wt t = ‖S.Ytop P N1 m t‖ / Sc.Ystar := hFr.2.2.2.2.2
  have hab := acoef_budget_of_layer P N1 k S m cj Sc (U_of CRc H) htin hT hpi
    (fun j ↦ AffineCore.Cascade.le_Cbar cj le_rfl) H.hH2A
  have hlz := lz_at P B N1 k S m (Cascade.rStar k m) B.etaN Cprime Sc (U_of CRc H) ht0
      htin hT hpi hwt
    (fun b ↦ universalOf_eta H.hB Cb Cprime cj H.hCR CRc (pow_pos H.hz 2) (le_max_right _ _) b)
    (fun b ↦ universalOf_F H.hB Cb Cprime cj H.hCR CRc (pow_pos H.hz 2) (le_max_right _ _) b)
    (fun b ↦ universalOf_f H.hB Cb Cprime cj H.hCR CRc (pow_pos H.hz 2) (le_max_right _ _) b)
    (fun b _ ↦ universalOf_Cbarp H.hB Cb Cprime cj H.hCR CRc (pow_pos H.hz 2)
      (le_max_right _ _) le_rfl)
    H.hB H.hF H.hFodd H.hFper H.hf H.hfev H.hf1 H.hf0 H.hramp H.hrampS H.hramp0 H.hPΘ
      H.hPΩ H.hYsm H.hYb
  exact ldo_inputs_of Sc (fieldsOf L) H.hah H.hbh H.haI H.hbI (U_of CRc H) hab.1 hab.2
    (ldo_propBound_of H.hah H.hbh (ampMatrix_eq_calA P N1 k S m H.haI H.hbI)
      (propBound_of_layer W P ε N1 k S m Sc H.hSc H.hH4p))
    (ystar_of_layer P N1 m Sc (U_of CRc H) H.hSc.2.1 H.hY (le_max_left _ _)) hlz

/-- The level data of layer `m`. -/
@[expose]
def dataOf {W : LemmaSWindows} {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj : ℕ → ℝ} {Sc : CascadeClasses.Scales}
    {L : AffineCore.Cascade.LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ}
    (CRc : ℕ → ℝ) (H : LayerHyps W P B ε N1 k S m Cb Cprime cj Sc L Minv ah bh) : LevelData :=
  levelDataOf (geomOf H) (U_of CRc H) (LC_of CRc H) (Cascade.rStar k m) (inputs_of CRc H)

/-- The coefficients of the layer satisfy the time class bounds `CoeffMem` in its level data, using
Lemma 5.2 (f) for `kinv`. -/
theorem coeffMem_of {W : LemmaSWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj : ℕ → ℝ} {Sc : CascadeClasses.Scales}
    {L : AffineCore.Cascade.LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ}
    (h52f : AffineCore.Cascade.ClassAlgebraStatement) (CRc : ℕ → ℝ)
    (H : LayerHyps W P B ε N1 k S m Cb Cprime cj Sc L Minv ah bh) :
    CoeffMem (dataOf CRc H) (fieldsOf L) (kapOf CRc H) (U_of CRc H).Cbar := by
  have hFr := H.hSc.1
  have hb := coeff_bundle_of_layer h52f W P N1 k S m Cb Sc L Minv (U_of CRc H)
    hFr.2.1 hFr.2.2.1 hFr.2.2.2.2.1
    (fun r b hb ↦ universalOf_Cbar H.hB Cb Cprime cj H.hCR CRc (pow_pos H.hz 2)
      (le_max_right _ _) hb)
    H.hkap H.hcp H.hCm H.hGt H.he1 H.hone H.hkapI H.hcpI H.hCmI H.hGtI H.he1I H.hp H.hMinv
      H.hH2c H.hH2z H.hz
  exact ⟨kap_of_nonneg CRc H, fun r ↦ (U_of CRc H).Cbar_nonneg r, hb.1, hb.2.1, hb.2.2.1,
      hb.2.2.2.1, hb.2.2.2.2⟩

/-- The three leaves of the level data of the layer. -/
theorem leaves_of {W : LemmaSWindows} {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj : ℕ → ℝ} {Sc : CascadeClasses.Scales}
    {L : AffineCore.Cascade.LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ}
    (h52f : AffineCore.Cascade.ClassAlgebraStatement) (CRc : ℕ → ℝ)
    (H : LayerHyps W P B ε N1 k S m Cb Cprime cj Sc L Minv ah bh) :
    (dataOf CRc H).LeafZ ∧ (dataOf CRc H).LeafTheta ∧ (dataOf CRc H).LeafOmega :=
  familyLeaves_fl (dataOf CRc H) (fieldsOf L) (coeffMem_of h52f CRc H) rfl rfl rfl rfl

/-- The three parity leaves of the level data of the layer. -/
theorem parityLeaves_of {W : LemmaSWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj : ℕ → ℝ} {Sc : CascadeClasses.Scales}
    {L : AffineCore.Cascade.LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ}
    (CRc : ℕ → ℝ) (H : LayerHyps W P B ε N1 k S m Cb Cprime cj Sc L Minv ah bh) :
    (dataOf CRc H).ParityLeafZ ∧ (dataOf CRc H).ParityLeafTheta ∧
    (dataOf CRc H).ParityLeafOmega :=
  familyParity_fl (dataOf CRc H) (fieldsOf L) rfl rfl rfl

/-- A family that starts at `V0of`, `W0of` and whose levels `1 ≤ n ≤ J` solve the statement's forced
systems, with `2J ≤ rStar k m + 1`, is the family of cascade levels of `dataOf` up to `J`. -/
theorem levels_of {W : LemmaSWindows} {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj : ℕ → ℝ} {Sc : CascadeClasses.Scales}
    {L : AffineCore.Cascade.LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ}
    (h52f : AffineCore.Cascade.ClassAlgebraStatement) (CRc : ℕ → ℝ)
    (H : LayerHyps W P B ε N1 k S m Cb Cprime cj Sc L Minv ah bh)
    {Y : ℕ → AffineCore.Cascade.LevelPair} {J : ℕ} (hJ : 2 * J ≤ Cascade.rStar k m + 1)
    (h0 : Y 0 = (V0of P N1 k S m Sc, W0of P N1 k S m Sc))
    (hsol : ∀ n, 1 ≤ n → n ≤ J →
      Cascade.SolvesForced Sc.toFrame ah bh (AffineCore.Cascade.fPair L Y n)
        (AffineCore.Cascade.yPair Y n)) :
    ∀ n, n ≤ J → Y n = (dataOf CRc H).levels n := by
  have hl := leaves_of h52f CRc H
  have hN0 : Sc.N ≠ 0 := (zero_lt_one.trans Sc.one_lt_N).ne'
  have hs0 : Sc.sigma ≠ 0 := (zero_lt_one.trans_le Sc.one_le_sigma).ne'
  have hagree : CoeffsAgree Sc.toFrame Sc L (fieldsOf L) :=
    coeffsAgree_fieldsOf (H.hN.trans H.hSc.2.1.symm) (H.hsig.trans H.hSc.2.2.1.symm)
      (H.hp.trans H.hSc.2.2.2.2.symm) H.hone hN0 hs0
  have hreg : CoeffsRegular Sc.toFrame L :=
    ⟨H.hkinv, H.hkap, fun j ↦ ⟨H.hcp j, H.hGt j, H.he1 j, fun l ↦ H.hCm j l⟩⟩
  exact lf_levels_eq_of_layer (contDiffOn_ampMatrix H.hah H.hbh) (inputs_of CRc H)
      hl.1 hl.2.1 hl.2.2
    hagree hreg hJ h0 hsol

/-- Such a family satisfies the level invariants of `dataOf` up to `J`. -/
theorem levelOK_of {W : LemmaSWindows} {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj : ℕ → ℝ} {Sc : CascadeClasses.Scales}
    {L : AffineCore.Cascade.LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ}
    (h52f : AffineCore.Cascade.ClassAlgebraStatement) (CRc : ℕ → ℝ)
    (H : LayerHyps W P B ε N1 k S m Cb Cprime cj Sc L Minv ah bh)
    {Y : ℕ → AffineCore.Cascade.LevelPair} {J : ℕ} (hJ : 2 * J ≤ Cascade.rStar k m + 1)
    (h0 : Y 0 = (V0of P N1 k S m Sc, W0of P N1 k S m Sc))
    (hsol : ∀ n, 1 ≤ n → n ≤ J →
      Cascade.SolvesForced Sc.toFrame ah bh (AffineCore.Cascade.fPair L Y n)
        (AffineCore.Cascade.yPair Y n)) :
    ∀ n, n ≤ J → (dataOf CRc H).LevelOK Y n :=
  have hl := leaves_of h52f CRc H
  ldo_levelOK_of_eq _ hl.1 hl.2.1 hl.2.2 (levels_of h52f CRc H hJ h0 hsol)

/-- Such a family has the level parities up to `J`. -/
theorem parityOK_of {W : LemmaSWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj : ℕ → ℝ} {Sc : CascadeClasses.Scales}
    {L : AffineCore.Cascade.LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ}
    (h52f : AffineCore.Cascade.ClassAlgebraStatement) (CRc : ℕ → ℝ)
    (H : LayerHyps W P B ε N1 k S m Cb Cprime cj Sc L Minv ah bh)
    {Y : ℕ → AffineCore.Cascade.LevelPair} {J : ℕ} (hJ : 2 * J ≤ Cascade.rStar k m + 1)
    (h0 : Y 0 = (V0of P N1 k S m Sc, W0of P N1 k S m Sc))
    (hsol : ∀ n, 1 ≤ n → n ≤ J →
      Cascade.SolvesForced Sc.toFrame ah bh (AffineCore.Cascade.fPair L Y n)
        (AffineCore.Cascade.yPair Y n)) :
    ∀ n, n ≤ J → LevelData.ParityOK Y n :=
  have hp := parityLeaves_of CRc H
  ldo_parityOK_of_eq _ hp.1 hp.2.1 hp.2.2 (levels_of h52f CRc H hJ h0 hsol)

end Assembly

end AffineCore.Construction.Cascade.LevelsOfLayerAux
