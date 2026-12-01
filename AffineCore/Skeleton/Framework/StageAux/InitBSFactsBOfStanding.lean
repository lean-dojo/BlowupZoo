/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Complex.ExponentialBounds

public import AffineCore.Skeleton.Framework.StageAux.InitBSFactsBOfStanding.BlendTilts

/-!
# Stage-side facts for the blend and steer starting states

Completes the fields of `GrowthAdequate.InitBSFactsB` for leaf data in the planting sub-standing:
the clock domination `s_clock_dom_of_standing`, the slope ratio fields `rb_num_pos_of_standing`,
`rb_aHi_nonneg_of_standing` and `rb_cap_of_standing`, and the frame caps `b_frame_of_standing`.
The relative tilt at the start of the steer lies in the steer band (`a3_vthTop_hi_of_standing`,
`a3_vthTop_lo_of_standing`) by the line inequalities `vthTop_hi_line_of_standing` and
`vthTop_lo_line_of_standing`. The times, the steer tilts and the drifts across the blend are in
`AffineCore.Skeleton.Framework.StageAux.InitBSFactsBOfStanding.TiltsAndDrifts` and
`AffineCore.Skeleton.Framework.StageAux.InitBSFactsBOfStanding.BlendTilts`.
-/

public section

noncomputable section
open Set
namespace AffineCore
namespace Skeleton
namespace StageAux
namespace InitBSFactsBOfStanding
open Protocol
section P
open Protocol BoxesGrowth GrowthAdequate

/-- Under the sub-standing, the old-layer margin of the clock is at most `lenLoR pTopLoR / 2`. -/
private theorem clock_dom_of_standing (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    (1 + d.cS.carried.aPrevTolR + d.cS.carried.aOldTolR + d.epsS ^ 2) *
        (d.epsS ^ 2 / (1 - d.epsS ^ 2)) * d.W.cSig ≤ d.cS.lenLoR * d.cS.pTopLoR / 2 := by
  obtain ⟨hεs28, -, -, -, -, -, -, -, -, hPR, hOR, hlen, hp, hcSig⟩ :=
    plantingLetters_of_standing d hst
  have hεs := hst.hεs
  have he : Real.exp 1 < 11 / 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2 : Real.exp 2 ≤ 121 / 16 := by cega
  have hem1 : (4 / 11 : ℝ) ≤ Real.exp (-1) := by cega
  have hε2 : d.epsS ^ 2 ≤ 1 / 784 := by nlinarith
  have hε2' : 0 ≤ d.epsS ^ 2 := sq_nonneg _
  have hfrac : d.epsS ^ 2 / (1 - d.epsS ^ 2) ≤ 1 / 392 := by cega
  have hfrac0 : 0 ≤ d.epsS ^ 2 / (1 - d.epsS ^ 2) := div_nonneg hε2' (by linarith)
  have hT : 1 + d.cS.carried.aPrevTolR + d.cS.carried.aOldTolR + d.epsS ^ 2 ≤ 6 := by linarith
  have hcSig0 : 0 ≤ d.W.cSig := by unfold StageWindows.cSig; exact (Real.exp_pos _).le
  have hL : (1 + d.cS.carried.aPrevTolR + d.cS.carried.aOldTolR + d.epsS ^ 2) *
      (d.epsS ^ 2 / (1 - d.epsS ^ 2)) * d.W.cSig ≤ 6 * (1 / 392) * (121 / 16) := by
    refine mul_le_mul (mul_le_mul hT hfrac hfrac0 (by norm_num)) (hcSig.trans he2) hcSig0
      (by norm_num)
  have hR : (3 / 4) * (4 / 11) / 2 ≤ d.cS.lenLoR * d.cS.pTopLoR / 2 := by nlinarith
  have : (6 : ℝ) * (1 / 392) * (121 / 16) < (3 / 4) * (4 / 11) / 2 := by norm_num
  linarith

/-- Under the sub-standing, the floor numerator of `acoef` in the blend is positive. -/
theorem rb_num_pos_of_standing (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    0 < (1 - d.cB.carried.aPrevTolA) * BoxesGeneric.sigAt d.pd (d.j - 1) ^ 2 *
        Real.sin ((d.cG.box.vthTopLoR - d.cB.vthTopDriftA) * BoxesGeneric.tiltScaleAt d.pd d.j) -
      |(BoxesGeneric.setupAt d.pd d.j).P.A0| - RecoverBPampBoxes.oldMassB d.cB d.pd d.j := by
  obtain ⟨h1, h2, -, h4, h5, -⟩ := plantingSide_of_standing d hst
  exact rb_num_pos_core d hst h1 h2 h4 h5 (floor_blend_of_standing d hst)

/-- Under the sub-standing, `|A0|` and the old gradient bounds sum to at most
`(lenLoR pTopLoR / 2) N target`, half the floor of the top gradient at the end of the steer. -/
theorem s_clock_dom_of_standing (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    |(Protocol.Readout.stageSetup d.pd d.j).P.A0| +
        ∑ i ∈ Finset.univ.erase (Fin.last d.j),
          (if i.val + 1 = d.j then
              (1 + d.cS.carried.aPrevTolR) * BoxesGeneric.sigAt d.pd (d.j - 1) ^ 2
            else (1 + d.cS.carried.aOldTolR) * BoxesGeneric.sigAt d.pd i ^ 2) ≤
      (d.cS.lenLoR * d.cS.pTopLoR / 2) *
        ((Protocol.Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j) *
          (Protocol.Readout.stageSetup d.pd d.j).inp.target) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, htP, htO, -⟩ := plantingSide_of_standing d hst
  exact s_clock_dom_core d hst htP htO (clock_dom_of_standing d hst)

/-- Under the sub-standing, `RecoverBPampBoxes.acoefHiBlend ≥ 0`. -/
theorem rb_aHi_nonneg_of_standing (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    0 ≤ RecoverBPampBoxes.acoefHiBlend d.cG d.cB d.pd d.j := by
  obtain ⟨h1, -, h3, -, -, h6, h7, -⟩ := plantingSide_of_standing d hst
  exact rb_aHi_nonneg_core d hst h1 h3 h6 h7 (rb_angle_le_of_standing d hst)

/-- Under the sub-standing with `Us0Facts`, the growth factor of the top amplitude over the blend is
at most `pTopHiR`, the field `rb_cap` of the blend start facts. -/
theorem rb_cap_of_standing (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d)
    (hus0 : GrowthAdequate.Us0Facts d.W d.P d.N1 d.k d.j (4 * d.L.kGyr * d.epsS)) :
    Real.exp (RecoverBPampBoxes.acoefHiBlend d.cG d.cB d.pd d.j *
        ((1 + d.cB.slopeMu) * (Frozen.ofStage d.cG.cap d.pd d.j).ustar0) *
        ((BoxesGeneric.setupAt d.pd d.j).inp.blendLen / (BoxesGeneric.setupAt d.pd d.j).inp.Gam)) ≤
      d.cB.pTopHiR := by
  obtain ⟨h1, -, h3, -, -, h6, h7, h8, h9, -⟩ := plantingSide_of_standing d hst
  have hgyr : 0 ≤ d.L.kGyr * d.epsS :=
    mul_nonneg hst.hL.kGyr_pos.le hst.hεs.le
  have hε4 : d.eps ≤ 1 / 4 := le_trans hst.hεle (le_trans (min_le_left _ _) (min_le_left _ _))
  have hcap := rb_cap_ofLetters (P := d.P) hst.hW hst.hL hst.hDom hst.hε hε4 hst.hεs hst.hsmall
  have eB : d.cB = BoxesGeneric.BlendBoxConsts.ofLetters d.W d.L d.eps d.epsS := hst.hcBeq
  have eG : d.cG.box = BoxesGrowth.Consts.ofLetters d.W d.L d.P d.eps d.epsS := by
    rw [hst.hcGeq]; rfl
  have h_rb_cap : ((1 + d.cB.carried.aPrevTolA) * (d.cG.box.vthTopHiR + d.cB.vthTopDriftA) +
          d.epsS * (3 + 2 * d.cB.carried.aOldTolA)) * (1 + d.cB.slopeMu) *
          (1 + d.L.kGyr * d.epsS) ≤
        (1 - d.epsS) * (d.cG.box.chiLoR * Real.exp (-d.cB.rhoTopDriftA)) *
          Real.log d.cB.pTopHiR := by grind
  exact rb_cap_core d hst hus0 hgyr h1 h3 h6 h7 h8 h9 h_rb_cap

/-- Under the sub-standing, the frozen frame caps fit `frameK / s_i` of the blend `confine`. -/
theorem b_frame_of_standing (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    ∀ i : Fin (d.j + 1), (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).normCap i ≤
      d.cB.conf.frameK / BoxesGeneric.tiltScaleAt d.pd i := by
  have hfr := BoxesGeneric.frameKOf_ge hst.hW hst.hP hst.hPW
  have e1 : d.cG.cap.normCapOne = Real.exp (BoxesGeneric.normCapG d.W) := by rw [hst.hcGeq]; rfl
  have e2 : d.cG.cap.normCapCoef = d.W.CK * Real.exp (BoxesGeneric.normCapG d.W) := by
    rw [hst.hcGeq]; rfl
  have e3 : d.cB.conf.frameK = BoxesGeneric.frameKOf d.W := by rw [hst.hcBeq]; rfl
  have e4 : BoxesGeneric.tiltScaleAt d.pd 0 = d.P.sStar := by rfl
  refine b_frame_of_caps d hst ?_ ?_
  · rw [e1, e3, e4]; exact hfr.2.2
  · rw [e2, e3]; exact hfr.2.1

/-- `(1 + T + T²)(1 + x) ≤ 1 + (T + x) + (T + x)²` for nonnegative `T`, `x` with `T + x ≤ 1`. -/
private theorem one_add_mul_le {T x : ℝ} (hT : 0 ≤ T) (hx : 0 ≤ x) (hs : T + x ≤ 1) :
    (1 + T + T ^ 2) * (1 + x) ≤ 1 + (T + x) + (T + x) ^ 2 := by
  have h2 : 0 ≤ T * x * (1 - T) := mul_nonneg (mul_nonneg hT hx) (by linarith)
  nlinarith [mul_nonneg hT hx, sq_nonneg x]

/-- `1 - (a + b) ≤ X (1 - b)` when `1 - a ≤ X` and `0 ≤ b ≤ 1`. -/
private theorem one_sub_mul_ge {X a b : ℝ} (hX : 1 - a ≤ X) (ha : 0 ≤ a) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) :
    1 - (a + b) ≤ X * (1 - b) := by nlinarith

/-- `1 + S + S² ≤ (1 + K)(1 - q)` when `2S + 2e ≤ K`, `q ≤ e/6` and `e ≤ 1/28`. -/
private theorem hi_rhs_le {S e K q : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1 / 4) (he0 : 0 < e)
    (he : e ≤ 1 / 28)
    (hK : 2 * S + 2 * e ≤ K) (hq : q ≤ e / 6) : 1 + S + S ^ 2 ≤ (1 + K) * (1 - q) := by nlinarith

/-- Under the sub-standing, the line inequality for the upper steer relative tilt edge. -/
theorem vthTop_hi_line_of_standing (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    (1 + 2 * ((d.L.kRhoIncr + 2 * (d.L.kRhoRate * d.W.CT)) * d.epsS)) ^ 2 *
        (1 + 2 * (BoxesGeneric.blendInnerDrift d.W d.L * d.epsS)) * (1 + 4 * (d.L.kChi * d.epsS)) *
        (1 + 2 * (d.L.kGrowthDrift * d.epsS)) ≤
      (1 + d.L.kVarthetaHi * d.epsS) * (1 - d.W.Cvth ^ 2 * d.epsS ^ 2 / 6) := by
  have hεs := hst.hεs
  have hL := hst.hL
  have hCS : 0 < d.W.CS := lt_trans zero_lt_one hst.hW.CS_gt
  have hCT : 0 ≤ d.W.CT := by unfold StageWindows.CT; linarith
  have hk2 := hL.kRhoIncr_pos; have hk3 := hL.kRhoRate_pos; have hk5 := hL.kGrowthDrift_pos
  have hkChi := hL.kChi_pos
  have hbid : 0 ≤ BoxesGeneric.blendInnerDrift d.W d.L :=
    StageAnalysis.StageLetters.blendInnerDrift_nonneg hst.hW hL
  have hdom := hst.hDom.kVarthetaHi_dom2
  have hsm := hst.hsmall.vthTop_small
  have hcv := hst.hsmall.cvth_sq_small
  have h28 := hst.hsmall.eps_28th
  set u := (d.L.kRhoIncr + 2 * (d.L.kRhoRate * d.W.CT)) * d.epsS with hu
  set b := BoxesGeneric.blendInnerDrift d.W d.L * d.epsS with hb
  set c := d.L.kChi * d.epsS with hc
  set g := d.L.kGrowthDrift * d.epsS with hg
  set S := 4 * u + 2 * b + 4 * c + 2 * g with hS
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hg0 : 0 ≤ g := by rw [hg]; positivity
  have hbid' : BoxesGeneric.blendInnerDrift d.W d.L = d.L.blendInnerDrift d.W := rfl
  have hCv2 : 0 ≤ d.W.Cvth ^ 2 * d.epsS := by positivity
  have hS1 : S ≤ 1 / 4 := by nlinarith
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have hK : 2 * S + 2 * d.epsS ≤ d.L.kVarthetaHi * d.epsS := by
    have e : (2 * (4 * (d.L.kRhoIncr + 2 * d.L.kRhoRate * d.W.CT) + 2 * d.L.blendInnerDrift d.W +
        4 * d.L.kChi + 2 * d.L.kGrowthDrift) + 2) * d.epsS = 2 * S + 2 * d.epsS := by linarith
    have := mul_le_mul_of_nonneg_right hdom hεs.le
    linarith
  have hP : (1 + 2 * u) ^ 2 * (1 + 2 * b) * (1 + 4 * c) * (1 + 2 * g) ≤ 1 + S + S ^ 2 := by
    have h1 : (1 + 2 * u) ^ 2 ≤ 1 + (2 * u + 2 * u) + (2 * u + 2 * u) ^ 2 := by nlinarith
    have h2 := one_add_mul_le (T := 2 * u + 2 * u) (x := 2 * b) (by positivity) (by positivity)
      (by linarith)
    have h3 := one_add_mul_le (T := 2 * u + 2 * u + 2 * b) (x := 4 * c) (by positivity)
      (by positivity) (by linarith)
    have h4 := one_add_mul_le (T := 2 * u + 2 * u + 2 * b + 4 * c) (x := 2 * g) (by positivity)
      (by positivity) (by linarith)
    have e : 2 * u + 2 * u + 2 * b + 4 * c + 2 * g = S := by rw [hS]; ring
    calc (1 + 2 * u) ^ 2 * (1 + 2 * b) * (1 + 4 * c) * (1 + 2 * g)
        ≤ (1 + (2 * u + 2 * u) + (2 * u + 2 * u) ^ 2) * (1 + 2 * b) * (1 + 4 * c) *
            (1 + 2 * g) := by
          gcongr
      _ ≤ (1 + (2 * u + 2 * u + 2 * b) + (2 * u + 2 * u + 2 * b) ^ 2) * (1 + 4 * c) *
            (1 + 2 * g) := by
          gcongr
      _ ≤ (1 + (2 * u + 2 * u + 2 * b + 4 * c) + (2 * u + 2 * u + 2 * b + 4 * c) ^ 2) *
            (1 + 2 * g) := by gcongr
      _ ≤ 1 + (2 * u + 2 * u + 2 * b + 4 * c + 2 * g) +
            (2 * u + 2 * u + 2 * b + 4 * c + 2 * g) ^ 2 := h4
      _ = 1 + S + S ^ 2 := by rw [e]
  have hε28 : d.epsS ≤ 1 / 28 := by linarith
  have hq : d.W.Cvth ^ 2 * d.epsS ^ 2 / 6 ≤ d.epsS / 6 := by
    have e : d.W.Cvth ^ 2 * d.epsS ^ 2 = (d.W.Cvth * d.W.Cvth * d.epsS) * d.epsS := by ring
    rw [e]
    have : (d.W.Cvth * d.W.Cvth * d.epsS) * d.epsS ≤ 1 * d.epsS :=
      mul_le_mul_of_nonneg_right hcv hεs.le
    linarith
  have hR := hi_rhs_le hS0 hS1 hεs hε28 hK hq
  exact hP.trans hR

/-- Under the sub-standing, the line inequality for the lower steer relative tilt edge. -/
theorem vthTop_lo_line_of_standing (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    2 / 3 - d.L.kVarthetaFloor * d.epsS ≤
      2 / 3 * ((1 - 2 * ((d.L.kRhoIncr + 2 * (d.L.kRhoRate * d.W.CT)) * d.epsS) / 2) ^ 2 *
          (1 - BoxesGeneric.blendInnerDrift d.W d.L * d.epsS)) * (1 - 4 / 3 * (d.L.kChi * d.epsS)) *
        (1 - 2 * (d.L.kGrowthDrift * d.epsS)) * (1 - d.epsS ^ 2 / 6) := by
  have hεs := hst.hεs
  have hL := hst.hL
  have hCS : 0 < d.W.CS := lt_trans zero_lt_one hst.hW.CS_gt
  have hCT : 0 ≤ d.W.CT := by unfold StageWindows.CT; linarith
  have hk2 := hL.kRhoIncr_pos; have hk3 := hL.kRhoRate_pos; have hk5 := hL.kGrowthDrift_pos
  have hkChi := hL.kChi_pos
  have hbid : 0 ≤ BoxesGeneric.blendInnerDrift d.W d.L :=
    StageAnalysis.StageLetters.blendInnerDrift_nonneg hst.hW hL
  have hdom := hst.hDom.kVarthetaFloor_dom2
  have hsm := hst.hsmall.vthTop_small
  have h28 := hst.hsmall.eps_28th
  set u := (d.L.kRhoIncr + 2 * (d.L.kRhoRate * d.W.CT)) * d.epsS with hu
  set b := BoxesGeneric.blendInnerDrift d.W d.L * d.epsS with hb
  set c := d.L.kChi * d.epsS with hc
  set g := d.L.kGrowthDrift * d.epsS with hg
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hg0 : 0 ≤ g := by rw [hg]; positivity
  have hS4 : 4 * u + 2 * b + 4 * c + 2 * g ≤ 1 / 4 := by nlinarith
  have hK : 2 * u + b + 2 * c + 2 * g + 2 * d.epsS ≤ d.L.kVarthetaFloor * d.epsS := by
    have := mul_le_mul_of_nonneg_right hdom hεs.le
    linarith
  have h2u : (1 - 2 * u / 2) ^ 2 = (1 - u) ^ 2 := by ring
  have hP : 1 - (u + u + b + 4 / 3 * c + 2 * g + d.epsS ^ 2 / 6) ≤
      ((1 - 2 * u / 2) ^ 2 * (1 - b)) * (1 - 4 / 3 * c) * (1 - 2 * g) * (1 - d.epsS ^ 2 / 6) := by
    rw [h2u]
    have s1 : 1 - (u + u) ≤ (1 - u) ^ 2 := by nlinarith
    have s2 := one_sub_mul_ge s1 (by positivity) hb0 (by linarith)
    have s3 := one_sub_mul_ge s2 (by positivity) (b := 4 / 3 * c) (by positivity) (by linarith)
    have s4 := one_sub_mul_ge s3 (by positivity) (b := 2 * g) (by positivity) (by linarith)
    have s5 := one_sub_mul_ge s4 (by positivity) (b := d.epsS ^ 2 / 6) (by positivity)
      (by nlinarith)
    simpa only [add_assoc] using s5
  have hfin : 2 / 3 - d.L.kVarthetaFloor * d.epsS ≤
      2 / 3 * (1 - (u + u + b + 4 / 3 * c + 2 * g + d.epsS ^ 2 / 6)) := by nlinarith
  calc 2 / 3 - d.L.kVarthetaFloor * d.epsS
      ≤ 2 / 3 * (1 - (u + u + b + 4 / 3 * c + 2 * g + d.epsS ^ 2 / 6)) := hfin
    _ ≤ 2 / 3 * (((1 - 2 * u / 2) ^ 2 * (1 - b)) * (1 - 4 / 3 * c) * (1 - 2 * g) *
        (1 - d.epsS ^ 2 / 6)) := by linarith
    _ = _ := by ring

/-- Under the sub-standing, the relative tilt at the start of the steer is below the upper steer
edge. -/
theorem a3_vthTop_hi_of_standing (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    Real.arcsin (Real.sin
        (BoxesGeneric.tiltScaleAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j) *
        Real.exp d.cS.carried.rhoDriftPrevA /
        (d.cS.chiSharpLoA * (d.cG.box.chiLoR * Real.exp (-d.cB.rhoTopDriftR)))) ≤
      d.cS.vthTopHiR * BoxesGeneric.tiltScaleAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j :=
  a3_vthTop_hi_of_line d hst (vthTop_hi_line_of_standing d hst)

/-- Under the sub-standing, the relative tilt at the start of the steer is above the lower steer
edge. -/
theorem a3_vthTop_lo_of_standing (d : Leaves.LeafData) (hst : GrowthPlanting.SubStanding d) :
    d.cS.vthTopLoR * BoxesGeneric.tiltScaleAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j ≤
      Real.arcsin (Real.sin
        (BoxesGeneric.tiltScaleAt (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j) *
        Real.exp (-d.cS.carried.rhoDriftPrevA) /
        (d.cS.chiSharpHiA * (d.cG.box.chiHiR * Real.exp d.cB.rhoTopDriftR))) :=
  a3_vthTop_lo_of_line d hst (vthTop_lo_line_of_standing d hst)

end P

end InitBSFactsBOfStanding
end StageAux
end Skeleton
end AffineCore
