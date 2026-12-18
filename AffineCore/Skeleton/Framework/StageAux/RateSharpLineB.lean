/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.InitBSFactsBOfStanding.BlendTilts
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

import AffineCore.Skeleton.Framework.StageAux.RateSharpSched
public import AffineCore.Skeleton.Framework.StageAux.BlendParentSharpSizes
import AffineCore.Skeleton.Construction.StageAnalysis.RecoverBCompactSchedAux
public import CAS.CEGA
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Line B of the sharp blend rate

In standing at a stage `j ≥ 2`, bounds the feedback difference cap of the blend, taken at the sharp
tilt `PhiSharp` and the sharp vorticity `OmSharp` of the layer below the newest and divided by `sin`
of the lowest top tilt, by `kLogCoef · frakSAt j` (`line_b_of_standing`). On the way it bounds the
forcing `phiPrevForcingB` of the tilt below the newest by `56 CW Cvth tiltScale frakSAt`, `PhiSharp`
by `162 CW Cvth frakSAt / sigma (j - 1)` and `OmSharp` by `259 CW Cvth frakSAt / tiltScale`, using
the tilt and tolerance windows of the blend box constants.
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.RateSharpSched

open Protocol BoxesGeneric

/-- In standing, the older vorticity bound of the blend boxes lies in `[0, 2 CW]`. -/
theorem omOldAbsB_le (d : Leaves.LeafData) (hst : Leaves.GenStanding d) :
    0 ≤ (BlendRates.omOldAbsB d.cB) ∧ (BlendRates.omOldAbsB d.cB) ≤ 2 * d.W.CW :=
  ⟨BlendRates.omOldAbsB_nonneg d.cB,
    InitBSFactsBOfStanding.omOldAbsB_le d hst.toSubStanding⟩

/-- In standing, `εs ≤ 1/16`, the tilt scale lies in `[0, εs]` and the top tilt cap lies between the
tilt scale and `5/4` of it. -/
theorem cap_window (d : Leaves.LeafData) (hst : Leaves.GenStanding d) :
    d.epsS ≤ 1 / 16 ∧ 0 ≤ (tiltScaleAt d.pd d.j) ∧ (tiltScaleAt d.pd d.j) ≤ d.epsS ∧
    (tiltScaleAt d.pd d.j)
        ≤ (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) ∧ (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)
        ≤ 5 / 4 * (tiltScaleAt d.pd d.j) := by
  have hj := hst.one_le
  have hsub := hst.toSubStanding
  obtain ⟨hε16, hbid, hbid0⟩ := InitBSFactsBOfStanding.eps_small_of_blend_rate d hsub
    hst.hsmall.blend_rate_small
  have hcap := InitBSFactsBOfStanding.vthTopCap_eq d hsub
  have hs := tilt_window d hst (d.j + 1) (by omega) le_rfl
  rw [← tiltScaleAt_eq_tiltAlong] at hs
  have hεs := hst.hεs
  have hp : 0 ≤ 2 * (blendInnerDrift d.W d.L * d.epsS) * (tiltScaleAt d.pd d.j) := by cas
  refine ⟨hε16, hs.1.le, hs.2, ?_, ?_⟩
  · rw [hcap]; nlinarith
  · rw [hcap]
    have : 2 * (blendInnerDrift d.W d.L * d.epsS) * (tiltScaleAt d.pd d.j) ≤ 1 / 4 *
        (tiltScaleAt d.pd d.j) :=
      mul_le_mul_of_nonneg_right (by linarith) hs.1.le
    nlinarith

/-- In standing, the tilt bound `phiPrevA tiltScale + vthTopCap` lies in `[0, 21/16 tiltScale]` and
has cosine at least `1/2`. -/
private theorem phiT_window (d : Leaves.LeafData) (hst : Leaves.GenStanding d) :
    0 ≤ (d.cB.phiPrevA * tiltScaleAt d.pd d.j
        + BlendCaps.vthTopCap d.cG d.cB d.pd d.j) ∧ (d.cB.phiPrevA * tiltScaleAt d.pd d.j
        + BlendCaps.vthTopCap d.cG d.cB d.pd d.j) ≤ 21 / 16 * (tiltScaleAt d.pd d.j) ∧ 1 / 2
        ≤ Real.cos (d.cB.phiPrevA * tiltScaleAt d.pd d.j
        + BlendCaps.vthTopCap d.cG d.cB d.pd d.j) := by
  have hsub := hst.toSubStanding
  obtain ⟨h0, h1, h2⟩ := InitBSFactsBOfStanding.phiTop_envelope_le d hsub
  exact ⟨h0, h1, InitBSFactsBOfStanding.half_le_cos h0 (by linarith)⟩

/-- In standing, the sine of the lowest top tilt of the blend is at least `2/5 tiltScale` and the
cosine of the highest is at least `1/2`. -/
theorem topTilt_window (d : Leaves.LeafData) (hst : Leaves.GenStanding d) :
    2 / 5 * (tiltScaleAt d.pd d.j) ≤ Real.sin (BlendReadings.phiTopLoBlend d.cG d.cB d.pd d.j) ∧
    1 / 2 ≤ Real.cos (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j) := by
  obtain ⟨hε16, hs0, hsε, -, -⟩ := cap_window d hst
  have hεs := hst.hεs
  have hLo : d.cG.box.vthTopLoR = 1 - d.L.kGrowthDrift * d.epsS := by rw [hst.hcGeq]; rfl
  have hHi : d.cG.box.vthTopHiR = 1 := by rw [hst.hcGeq]; rfl
  have hD : d.cB.vthTopDriftA = 2 * (blendInnerDrift d.W d.L * d.epsS) := by rw [hst.hcBeq]; rfl
  have hR : d.cB.phiPrevR = Real.exp 1 * d.L.kF * d.epsS := by rw [hst.hcBeq]; rfl
  have hsm := hst.hsmall.tiltfloor_small
  have hkF := hst.hL.kF_pos; have hkG := hst.hL.kGrowthDrift_pos
  have hbid0 : 0 ≤ blendInnerDrift d.W d.L :=
    StageAnalysis.StageLetters.blendInnerDrift_nonneg hst.hW hst.hL
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hcoefLo : 3 / 4 ≤ d.cG.box.vthTopLoR - d.cB.vthTopDriftA - d.cB.phiPrevR := by
    rw [hLo, hD, hR]
    have : Real.exp 1 * d.L.kF * d.epsS ≤ 3 * d.L.kF * d.epsS :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hkF.le) hεs.le
    nlinarith
  have hcoefHi : d.cG.box.vthTopHiR + d.cB.vthTopDriftA + d.cB.phiPrevR ≤ 2 := by nlinarith
  have hcoefHi0 : 0 ≤ d.cG.box.vthTopHiR + d.cB.vthTopDriftA + d.cB.phiPrevR := by cas
  constructor
  · unfold BlendReadings.phiTopLoBlend
    have hx0 : 0 ≤ (d.cG.box.vthTopLoR - d.cB.vthTopDriftA - d.cB.phiPrevR) *
        (tiltScaleAt d.pd d.j) := by positivity
    have hx1 : (d.cG.box.vthTopLoR - d.cB.vthTopDriftA - d.cB.phiPrevR) * (tiltScaleAt d.pd d.j)
        ≤ Real.pi / 2 := by
      have : d.cG.box.vthTopLoR - d.cB.vthTopDriftA - d.cB.phiPrevR ≤ 2 := by nlinarith
      have := Real.pi_gt_three
      nlinarith
    have hsin := Real.mul_le_sin hx0 hx1
    have hπ : 3 / 5 ≤ 2 / Real.pi := by cega
    calc 2 / 5 * (tiltScaleAt d.pd d.j) ≤ 3 / 5 * (3 / 4 * (tiltScaleAt d.pd d.j)) := by nlinarith
      _ ≤ 2 / Real.pi * ((d.cG.box.vthTopLoR - d.cB.vthTopDriftA - d.cB.phiPrevR) *
          (tiltScaleAt d.pd d.j)) :=
          mul_le_mul hπ (by nlinarith) (by positivity) (by positivity)
      _ ≤ _ := hsin
  · unfold BlendReadings.phiTopHiBlend
    refine InitBSFactsBOfStanding.half_le_cos (by positivity) ?_
    nlinarith

/-- In standing at `j ≥ 2`, the two parts of the bracket of the previous-tilt forcing are
nonnegative and bounded: the older vorticity bound `omOldAbsB` times
`∑_{q < j - 1} sigAt q · oldTiltSumB q` is at most `10 CW Cvth frakSAt`, and `omOldAbsB · vthTopCap`
times `∑_{q < j - 1} sigAt q` is at most `10/3 CW εs frakSAt`. -/
private theorem omA_omVB_le (d : Leaves.LeafData) (hst : Leaves.GenStanding d) (hj2 : 2 ≤ d.j) :
    0 ≤ (BlendRates.omOldAbsB d.cB) * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        sigAt d.pd q.val * BlendRates.oldTiltSumB d.cB d.pd d.j q else 0) ∧
            (BlendRates.omOldAbsB d.cB) * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        sigAt d.pd q.val * BlendRates.oldTiltSumB d.cB d.pd d.j q else 0)
            ≤ 10 * d.W.CW * d.W.Cvth * (BlendTrackReadback.frakSAt d.pd d.j) ∧
    0 ≤ (BlendRates.omOldAbsB d.cB) * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) * (∑ q : Fin (d.j
        + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0) ∧ (BlendRates.omOldAbsB d.cB)
        * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) * (∑ q : Fin (d.j
        + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0) ≤ 10 / 3 * d.W.CW * (d.epsS *
        (BlendTrackReadback.frakSAt d.pd d.j)) := by
  obtain ⟨hω0, hω⟩ := omOldAbsB_le d hst
  obtain ⟨hε16, hs0, _, hVlo, hVhi⟩ := cap_window d hst
  have hA := sum_sig_oldTiltSumB_le d hst hj2
  have hB := sum_sig_prev_le d hst hj2
  have hx := sig_pp_mul_s_le d hst hj2
  have hεs := hst.hεs
  have hCW : 1 ≤ d.W.CW := by have := hst.hW.CW_gt; have := hst.hW.vbar_gt; linarith
  have hA0 : 0 ≤ (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        sigAt d.pd q.val * BlendRates.oldTiltSumB d.cB d.pd d.j q else 0) := by
    refine Finset.sum_nonneg fun q _ ↦ ?_
    split_ifs with hq
    · exact mul_nonneg
          (by rw [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq];
               exact (hst.hH.sigma_pos _ (by
        omega)).le)
        (oldTiltSumB_le d hst q (by have := Fin.lt_def.1 hq; simp [prevIdx] at this; omega)).1
    · exact le_rfl
  have hB0 : 0 ≤ (∑ q : Fin (d.j + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0) := by
    refine Finset.sum_nonneg fun q _ ↦ ?_
    split_ifs with hq
    · rw [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq]; exact
        (hst.hH.sigma_pos _ (by
        omega)).le
    · exact le_rfl
  have hV0 : 0 ≤ (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) := hs0.trans hVlo
  refine ⟨mul_nonneg hω0 hA0, ?_, mul_nonneg (mul_nonneg hω0 hV0) hB0, ?_⟩
  · calc (BlendRates.omOldAbsB d.cB) * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        sigAt d.pd q.val * BlendRates.oldTiltSumB d.cB d.pd d.j q else 0) ≤ (2 * d.W.CW)
            * (5 * d.W.Cvth * (BlendTrackReadback.frakSAt d.pd d.j)) :=
          mul_le_mul hω hA hA0 (by positivity)
      _ = 10 * d.W.CW * d.W.Cvth * (BlendTrackReadback.frakSAt d.pd d.j) := by ring
  · have h1 : (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) * (∑ q : Fin (d.j
      + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0) ≤ (5 / 4 * (tiltScaleAt d.pd d.j))
      * (4 / 3 * (sigAt d.pd (d.j - 2))) :=
      mul_le_mul hVhi hB hB0 (by positivity)
    have h2 : (tiltScaleAt d.pd d.j) * (sigAt d.pd (d.j - 2)) ≤ d.epsS *
        (BlendTrackReadback.frakSAt d.pd d.j) := by rw [mul_comm]; exact hx
    calc (BlendRates.omOldAbsB d.cB) * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)
        * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0)
        = (BlendRates.omOldAbsB d.cB) * ((BlendCaps.vthTopCap d.cG d.cB d.pd d.j)
        * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0)) := by ring
      _ ≤ (2 * d.W.CW) * ((5 / 4 * (tiltScaleAt d.pd d.j)) * (4 / 3 * (sigAt d.pd (d.j - 2)))) :=
          mul_le_mul hω h1 (mul_nonneg hV0 hB0) (by positivity)
      _ = 10 / 3 * d.W.CW * ((tiltScaleAt d.pd d.j) * (sigAt d.pd (d.j - 2))) := by ring
      _ ≤ 10 / 3 * d.W.CW * (d.epsS * (BlendTrackReadback.frakSAt d.pd d.j))
          := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- In standing at `j ≥ 2`, the tilt forcing `phiPrevForcingB` is nonnegative and at most
`56 CW Cvth tiltScale frakSAt`. -/
private theorem f0_le (d : Leaves.LeafData) (hst : Leaves.GenStanding d) (hj2 : 2 ≤ d.j) :
    0 ≤ (BlendTiltPrevRate.phiPrevForcingB d.cG d.cB d.pd d.j)
        ∧ (BlendTiltPrevRate.phiPrevForcingB d.cG d.cB d.pd d.j) ≤ 56 * d.W.CW * d.W.Cvth
        * ((tiltScaleAt d.pd d.j) * (BlendTrackReadback.frakSAt d.pd d.j)) := by
  obtain ⟨e1, e2⟩ := InitBSFactsBOfStanding.phiPrev_f0_brackets_eq d
  obtain ⟨hXA0, hXA, hXB0, hXB⟩ := omA_omVB_le d hst hj2
  obtain ⟨hε16, hs0, _, hVlo, hVhi⟩ := cap_window d hst
  obtain ⟨hφ0, hφ1, hcos⟩ := phiT_window d hst
  have hεs := hst.hεs
  have hfr := (frakSAt_pos d hst hj2).le
  have hCW : 1 ≤ d.W.CW := by have := hst.hW.CW_gt; have := hst.hW.vbar_gt; linarith
  have hCv := hst.hW.Cvth_gt
  have hV0 : 0 ≤ (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) := hs0.trans hVlo
  have hrat : (d.cB.phiPrevA * tiltScaleAt d.pd d.j
      + BlendCaps.vthTopCap d.cG d.cB d.pd d.j) / Real.cos (d.cB.phiPrevA * tiltScaleAt d.pd d.j
      + BlendCaps.vthTopCap d.cG d.cB d.pd d.j) ≤ 21 / 8 * (tiltScaleAt d.pd d.j) := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hrat0 : 0 ≤ (d.cB.phiPrevA * tiltScaleAt d.pd d.j
      + BlendCaps.vthTopCap d.cG d.cB d.pd d.j) / Real.cos (d.cB.phiPrevA * tiltScaleAt d.pd d.j
      + BlendCaps.vthTopCap d.cG d.cB d.pd d.j) := div_nonneg hφ0 (by linarith)
  unfold BlendTiltPrevRate.phiPrevForcingB
  rw [e1, e2]
  have hXB' : (BlendRates.omOldAbsB d.cB) * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)
      * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0)
      ≤ d.W.CW * d.W.Cvth * (BlendTrackReadback.frakSAt d.pd d.j) := by
    refine hXB.trans ?_
    have : 10 / 3 * d.epsS ≤ d.W.Cvth := by nlinarith
    have h0 : 0 ≤ d.W.CW * (BlendTrackReadback.frakSAt d.pd d.j) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this h0]
  constructor
  · exact add_nonneg (mul_nonneg hV0 (by linarith)) (mul_nonneg (by linarith) hrat0)
  · have h1 : (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) * (2 * (BlendRates.omOldAbsB d.cB)
      * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        sigAt d.pd q.val * BlendRates.oldTiltSumB d.cB d.pd d.j q else 0)
            + (BlendRates.omOldAbsB d.cB) * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)
            * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0)) ≤
        (5 / 4 * (tiltScaleAt d.pd d.j)) * (21 * d.W.CW * d.W.Cvth *
            (BlendTrackReadback.frakSAt d.pd d.j)) :=
      mul_le_mul hVhi (by linarith) (by linarith) (by positivity)
    have h2 : ((BlendRates.omOldAbsB d.cB) * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        sigAt d.pd q.val * BlendRates.oldTiltSumB d.cB d.pd d.j q else 0)
            + (BlendRates.omOldAbsB d.cB) * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)
            * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0))
            * ((d.cB.phiPrevA * tiltScaleAt d.pd d.j
            + BlendCaps.vthTopCap d.cG d.cB d.pd d.j) / Real.cos (d.cB.phiPrevA
                * tiltScaleAt d.pd d.j + BlendCaps.vthTopCap d.cG d.cB d.pd d.j)) ≤
        (11 * d.W.CW * d.W.Cvth * (BlendTrackReadback.frakSAt d.pd d.j)) * (21 / 8 *
            (tiltScaleAt d.pd d.j)) :=
      mul_le_mul (by linarith) hrat hrat0 (by positivity)
    have e3 : 5 / 4 * (tiltScaleAt d.pd d.j) * (21 * d.W.CW * d.W.Cvth *
        (BlendTrackReadback.frakSAt d.pd d.j)) +
        (11 * d.W.CW * d.W.Cvth * (BlendTrackReadback.frakSAt d.pd d.j)) * (21 / 8 *
            (tiltScaleAt d.pd d.j)) =
        441 / 8 * d.W.CW * d.W.Cvth * ((tiltScaleAt d.pd d.j) *
            (BlendTrackReadback.frakSAt d.pd d.j)) := by ring
    have e4 : 441 / 8 * d.W.CW * d.W.Cvth * ((tiltScaleAt d.pd d.j) *
        (BlendTrackReadback.frakSAt d.pd d.j)) ≤
        56 * d.W.CW * d.W.Cvth * ((tiltScaleAt d.pd d.j) *
            (BlendTrackReadback.frakSAt d.pd d.j)) := by
      have : 0 ≤ d.W.CW * d.W.Cvth * ((tiltScaleAt d.pd d.j) *
          (BlendTrackReadback.frakSAt d.pd d.j)) := by positivity
      nlinarith
    linarith [h1, h2, e3, e4]

/-- In standing at `j ≥ 2`, the sharp tilt `phiPrevForcingB e / Gam` is nonnegative, at most `1/8`,
and has cosine at least `1/2`. -/
private theorem PhiSharp_le (d : Leaves.LeafData) (hst : Leaves.GenStanding d) (hj2 : 2 ≤ d.j) :
    0 ≤ ((BlendTiltPrevRate.phiPrevForcingB d.cG d.cB d.pd d.j)
        * (1 / ((setupAt d.pd d.j).inp.Gam)) * Real.exp 1)
            ∧ ((BlendTiltPrevRate.phiPrevForcingB d.cG d.cB d.pd d.j)
            * (1 / ((setupAt d.pd d.j).inp.Gam)) * Real.exp 1) ≤ 191 * d.W.CW * d.W.Cvth
            * ((BlendTrackReadback.frakSAt d.pd d.j) / (sigAt d.pd (d.j - 1))) ∧
    ((BlendTiltPrevRate.phiPrevForcingB d.cG d.cB d.pd d.j)
        * (1 / ((setupAt d.pd d.j).inp.Gam)) * Real.exp 1) ≤ 1 / 8 ∧ 1 / 2
        ≤ Real.cos ((BlendTiltPrevRate.phiPrevForcingB d.cG d.cB d.pd d.j)
        * (1 / ((setupAt d.pd d.j).inp.Gam)) * Real.exp 1) := by
  obtain ⟨hf0, hf⟩ := f0_le d hst hj2
  obtain ⟨hε16, hs0, hsε, -, -⟩ := cap_window d hst
  have hiG := inv_Gam_le d hst
  have hG : 0 < ((setupAt d.pd d.j).inp.Gam) := by
    rw [InitBSFactsBOfStanding.Gam_eq]; exact hst.sched.Gam_pos
  have hσ : 0 < (sigAt d.pd (d.j - 1))
      := InitBSFactsBOfStanding.sigAt_prev_pos d hst.toSubStanding
  have hs : 0 < (tiltScaleAt d.pd d.j) := by
    rw [tiltScaleAt_eq_tiltAlong]; exact (tilt_window d hst (d.j + 1) (by omega) le_rfl).1
  have hfr := frakSAt_pos d hst hj2
  have hfrε := frakSAt_le_eps_s_sig d hst hj2
  have hCW : 1 ≤ d.W.CW := by have := hst.hW.CW_gt; have := hst.hW.vbar_gt; linarith
  have hCv := hst.hW.Cvth_gt
  have htiny := CW_Cvth_sq_eps_le d hst
  have hεs := hst.hεs
  have he : Real.exp 1 ≤ 68 / 25 := by have := Real.exp_one_lt_d9; linarith
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have h0 : 0 ≤ ((BlendTiltPrevRate.phiPrevForcingB d.cG d.cB d.pd d.j)
      * (1 / ((setupAt d.pd d.j).inp.Gam)) * Real.exp 1) := by positivity
  have h1 : (BlendTiltPrevRate.phiPrevForcingB d.cG d.cB d.pd d.j)
      * (1 / ((setupAt d.pd d.j).inp.Gam)) ≤ 56 * d.W.CW * d.W.Cvth * ((tiltScaleAt d.pd d.j) *
      (BlendTrackReadback.frakSAt d.pd d.j)) *
      (5 / 4 / ((sigAt d.pd (d.j - 1)) * (tiltScaleAt d.pd d.j)))
          := mul_le_mul hf hiG (by positivity) (by positivity)
  have e1 : 56 * d.W.CW * d.W.Cvth * ((tiltScaleAt d.pd d.j) *
      (BlendTrackReadback.frakSAt d.pd d.j)) * (5 / 4 / ((sigAt d.pd (d.j - 1)) *
      (tiltScaleAt d.pd d.j))) =
      70 * d.W.CW * d.W.Cvth * ((BlendTrackReadback.frakSAt d.pd d.j) / (sigAt d.pd (d.j - 1)))
          := by grind
  rw [e1] at h1
  have h2 : ((BlendTiltPrevRate.phiPrevForcingB d.cG d.cB d.pd d.j)
      * (1 / ((setupAt d.pd d.j).inp.Gam)) * Real.exp 1) ≤ 70 * d.W.CW * d.W.Cvth
      * ((BlendTrackReadback.frakSAt d.pd d.j) / (sigAt d.pd (d.j - 1))) * Real.exp 1 :=
    mul_le_mul_of_nonneg_right h1 he0.le
  have hmain : ((BlendTiltPrevRate.phiPrevForcingB d.cG d.cB d.pd d.j)
      * (1 / ((setupAt d.pd d.j).inp.Gam)) * Real.exp 1) ≤ 191 * d.W.CW * d.W.Cvth
      * ((BlendTrackReadback.frakSAt d.pd d.j) / (sigAt d.pd (d.j - 1))) := by
    have hp : 0 ≤ d.W.CW * d.W.Cvth * ((BlendTrackReadback.frakSAt d.pd d.j) /
        (sigAt d.pd (d.j - 1))) := by positivity
    nlinarith [h2, mul_le_mul_of_nonneg_left he hp]
  have hratio : (BlendTrackReadback.frakSAt d.pd d.j) / (sigAt d.pd (d.j - 1)) ≤ d.epsS *
      (tiltScaleAt d.pd d.j) := by
    rw [div_le_iff₀ hσ]
    have e0 : d.epsS * (tiltScaleAt d.pd d.j) * (sigAt d.pd (d.j - 1)) = d.epsS
        * ((tiltScaleAt d.pd d.j) * (sigAt d.pd (d.j - 1))) := by ring
    rw [e0]; exact hfrε
  have hsmall : 191 * d.W.CW * d.W.Cvth * ((BlendTrackReadback.frakSAt d.pd d.j) /
      (sigAt d.pd (d.j - 1))) ≤ 1 / 8 := by
    have h3 : (BlendTrackReadback.frakSAt d.pd d.j) / (sigAt d.pd (d.j - 1)) ≤ d.epsS * d.epsS
        := hratio.trans (by nlinarith)
    have h4 : d.W.CW * d.W.Cvth * d.epsS ≤ 1 / 65536 := by
      have hc2 : d.W.Cvth ≤ d.W.Cvth ^ 2 := by nlinarith
      have : d.W.CW * d.W.Cvth ≤ d.W.CW * d.W.Cvth ^ 2
          := mul_le_mul_of_nonneg_left hc2 (by linarith)
      nlinarith
    calc 191 * d.W.CW * d.W.Cvth * ((BlendTrackReadback.frakSAt d.pd d.j) / (sigAt d.pd (d.j - 1)))
        ≤ 191 * d.W.CW * d.W.Cvth * (d.epsS * d.epsS) := by
          exact mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 191 * (d.W.CW * d.W.Cvth * d.epsS) * d.epsS := by ring
      _ ≤ 191 * (1 / 65536) * (1 / 16) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left h4 (by norm_num)) hε16 hεs.le (by positivity)
      _ ≤ 1 / 8 := by norm_num
  refine ⟨h0, hmain, hmain.trans hsmall, ?_⟩
  exact InitBSFactsBOfStanding.half_le_cos h0 (by linarith)

/-- In standing at `j ≥ 2`, the sharp vorticity is nonnegative and at most
`480 CW Cvth frakSAt / tiltScale`. -/
theorem OmSharp_le (d : Leaves.LeafData) (hst : Leaves.GenStanding d) (hj2 : 2 ≤ d.j) :
    0 ≤ ((1 + d.cB.carried.aPrevTolA) * (sigAt d.pd (d.j - 1)) ^ 2
        * ((BlendTiltPrevRate.phiPrevForcingB d.cG d.cB d.pd d.j)
        * (1 / ((setupAt d.pd d.j).inp.Gam)) * Real.exp 1)
        * (1 / ((setupAt d.pd d.j).inp.Gam))) ∧ ((1 + d.cB.carried.aPrevTolA) *
        (sigAt d.pd (d.j - 1)) ^ 2 * ((BlendTiltPrevRate.phiPrevForcingB d.cG d.cB d.pd d.j)
        * (1 / ((setupAt d.pd d.j).inp.Gam)) * Real.exp 1) * (1 / ((setupAt d.pd d.j).inp.Gam)))
        ≤ 480 * d.W.CW * d.W.Cvth * ((BlendTrackReadback.frakSAt d.pd d.j) /
        (tiltScaleAt d.pd d.j)) := by
  obtain ⟨hΦ0, hΦ, -, -⟩ := PhiSharp_le d hst hj2
  have hiG := inv_Gam_le d hst
  have hG : 0 < ((setupAt d.pd d.j).inp.Gam) := by
    rw [InitBSFactsBOfStanding.Gam_eq]; exact hst.sched.Gam_pos
  have hσ : 0 < (sigAt d.pd (d.j - 1))
      := InitBSFactsBOfStanding.sigAt_prev_pos d hst.toSubStanding
  have hs : 0 < (tiltScaleAt d.pd d.j) := by
    rw [tiltScaleAt_eq_tiltAlong]; exact (tilt_window d hst (d.j + 1) (by omega) le_rfl).1
  have hfr := frakSAt_pos d hst hj2
  have hCW : 1 ≤ d.W.CW := by have := hst.hW.CW_gt; have := hst.hW.vbar_gt; linarith
  have hCv := hst.hW.Cvth_gt
  have haA : d.cB.carried.aPrevTolA =
      2 * ((d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS + d.L.kARate * d.W.CT * d.epsS) := by
    rw [hst.hcBeq]; rfl
  have haA1 : 0 ≤ d.cB.carried.aPrevTolA ∧ d.cB.carried.aPrevTolA ≤ 1 := by
    rw [haA]
    have hdom := hst.hDom.kEpsA_dom2; have hhalf := hst.hsmall.aPrevTol_half
    have hεs := hst.hεs
    have := hst.hL.kClock_pos; have := hst.hL.kRhoIncr_pos; have := hst.hL.kARate_pos
    have hCT : d.W.CT = 2 * d.W.CS := rfl; have := hst.hW.CS_gt
    have hCT0 : 0 ≤ d.W.CT := by rw [hCT]; linarith
    have h1 := mul_le_mul_of_nonneg_right hdom hεs.le
    have hKε0 : 0 ≤ d.L.kARate * d.W.CT * d.epsS := by positivity
    constructor
    · positivity
    · nlinarith [h1, hKε0, hhalf]
  refine ⟨by have := haA1.1; positivity, ?_⟩
  have h1 : (1 + d.cB.carried.aPrevTolA) * (sigAt d.pd (d.j - 1)) ^ 2 ≤ 2 *
      (sigAt d.pd (d.j - 1)) ^ 2 := by nlinarith [haA1.2]
  have h2 : ((BlendTiltPrevRate.phiPrevForcingB d.cG d.cB d.pd d.j)
      * (1 / ((setupAt d.pd d.j).inp.Gam)) * Real.exp 1) * (1 / ((setupAt d.pd d.j).inp.Gam))
      ≤ 191 * d.W.CW * d.W.Cvth * ((BlendTrackReadback.frakSAt d.pd d.j) / (sigAt d.pd (d.j - 1))) *
      (5 / 4 / ((sigAt d.pd (d.j - 1)) * (tiltScaleAt d.pd d.j)))
          := mul_le_mul hΦ hiG (by positivity) (by positivity)
  calc ((1 + d.cB.carried.aPrevTolA) * (sigAt d.pd (d.j - 1)) ^ 2
      * ((BlendTiltPrevRate.phiPrevForcingB d.cG d.cB d.pd d.j)
      * (1 / ((setupAt d.pd d.j).inp.Gam)) * Real.exp 1) * (1 / ((setupAt d.pd d.j).inp.Gam)))
      = (1 + d.cB.carried.aPrevTolA) * (sigAt d.pd (d.j - 1)) ^ 2
      * (((BlendTiltPrevRate.phiPrevForcingB d.cG d.cB d.pd d.j)
      * (1 / ((setupAt d.pd d.j).inp.Gam)) * Real.exp 1) * (1 / ((setupAt d.pd d.j).inp.Gam)))
      := by ring
    _ ≤ (2 * (sigAt d.pd (d.j - 1)) ^ 2) * (191 * d.W.CW * d.W.Cvth
        * ((BlendTrackReadback.frakSAt d.pd d.j) / (sigAt d.pd (d.j - 1))) *
        (5 / 4 / ((sigAt d.pd (d.j - 1)) * (tiltScaleAt d.pd d.j)))) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 955 / 2 * d.W.CW * d.W.Cvth * ((BlendTrackReadback.frakSAt d.pd d.j) /
        (tiltScaleAt d.pd d.j)) := by grind
    _ ≤ 480 * d.W.CW * d.W.Cvth * ((BlendTrackReadback.frakSAt d.pd d.j) /
        (tiltScaleAt d.pd d.j)) := by
        have : 0 ≤ d.W.CW * d.W.Cvth * ((BlendTrackReadback.frakSAt d.pd d.j) /
            (tiltScaleAt d.pd d.j)) := by positivity
        nlinarith

/-- In standing, `aPrevTolA ∈ [0, 1/2]`, `aOldTolA = 2 ε` and `0 < ε ≤ 1/4`. -/
theorem carried_tol_window (d : Leaves.LeafData) (hst : Leaves.GenStanding d) :
    0 ≤ d.cB.carried.aPrevTolA ∧ d.cB.carried.aPrevTolA ≤ 1 / 2 ∧
    d.cB.carried.aOldTolA = 2 * d.eps ∧ 0 < d.eps ∧ d.eps ≤ 1 / 4 := by
  have haA : d.cB.carried.aPrevTolA =
      2 * ((d.L.kClock + 4 * d.L.kRhoIncr) * d.epsS + d.L.kARate * d.W.CT * d.epsS) := by
    rw [hst.hcBeq]; rfl
  have haO : d.cB.carried.aOldTolA = 2 * d.eps := by rw [hst.hcBeq]; rfl
  have hε4 : d.eps ≤ 1 / 4 := (hst.hεle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hdom := hst.hDom.kEpsA_dom2; have hq := hst.hsmall.epsA_quarter
  have hεs := hst.hεs
  have := hst.hL.kClock_pos; have := hst.hL.kRhoIncr_pos; have hkA := hst.hL.kARate_pos
  have hCT : d.W.CT = 2 * d.W.CS := rfl; have := hst.hW.CS_gt
  have hCT0 : 0 ≤ d.W.CT := by rw [hCT]; linarith
  have h1 := mul_le_mul_of_nonneg_right hdom hεs.le
  have hKε0 : 0 ≤ d.L.kARate * d.W.CT * d.epsS := by positivity
  rw [haA]
  refine ⟨by positivity, by nlinarith [h1, hKε0, hq], haO, hst.hε, hε4⟩

/-- In standing, `1 / Gam ≤ 17/16 / (sigma (j - 1) tiltScale)`. -/
private theorem inv_Gam_le_sharp (d : Leaves.LeafData) (hst : Leaves.GenStanding d) :
    1 / (setupAt d.pd d.j).inp.Gam ≤ 17 / 16 / (sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j) := by
  have hj := hst.one_le
  obtain ⟨hε16, -, -, -, -⟩ := cap_window d hst
  have hsg := InitBSFactsBOfStanding.s_sigma_le_Gam d hst.toSubStanding
  have hG : 0 < (setupAt d.pd d.j).inp.Gam := by
    rw [InitBSFactsBOfStanding.Gam_eq]; exact hst.sched.Gam_pos
  have hσ : 0 < sigAt d.pd (d.j - 1) := InitBSFactsBOfStanding.sigAt_prev_pos d
    hst.toSubStanding
  have hs : 0 < tiltScaleAt d.pd d.j := by
    rw [tiltScaleAt_eq_tiltAlong]; exact (tilt_window d hst (d.j + 1) (by omega) le_rfl).1
  rw [div_le_div_iff₀ hG (mul_pos hσ hs)]
  nlinarith

/-- In standing at `j ≥ 2`, the sharp tilt is at most `162 CW Cvth frakSAt / sigma (j - 1)`. -/
private theorem PhiSharp_le_sharp (d : Leaves.LeafData) (hst : Leaves.GenStanding d)
    (hj2 : 2 ≤ d.j) :
    ((BlendTiltPrevRate.phiPrevForcingB d.cG d.cB d.pd d.j) * (1 / ((setupAt d.pd d.j).inp.Gam))
        * Real.exp 1) ≤ 162 * d.W.CW * d.W.Cvth * ((BlendTrackReadback.frakSAt d.pd d.j) /
        (sigAt d.pd (d.j - 1))) := by
  obtain ⟨_, hf⟩ := f0_le d hst hj2
  have hiG := inv_Gam_le_sharp d hst
  have hG : 0 < ((setupAt d.pd d.j).inp.Gam) := by
    rw [InitBSFactsBOfStanding.Gam_eq]; exact hst.sched.Gam_pos
  have hσ : 0 < (sigAt d.pd (d.j - 1))
      := InitBSFactsBOfStanding.sigAt_prev_pos d hst.toSubStanding
  have hs : 0 < (tiltScaleAt d.pd d.j) := by
    rw [tiltScaleAt_eq_tiltAlong]; exact (tilt_window d hst (d.j + 1) (by omega) le_rfl).1
  have hfr := frakSAt_pos d hst hj2
  have hCW : 1 ≤ d.W.CW := by have := hst.hW.CW_gt; have := hst.hW.vbar_gt; linarith
  have hCv := hst.hW.Cvth_gt
  have he : Real.exp 1 ≤ 68 / 25 := by have := Real.exp_one_lt_d9; linarith
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have h1 : (BlendTiltPrevRate.phiPrevForcingB d.cG d.cB d.pd d.j)
      * (1 / ((setupAt d.pd d.j).inp.Gam)) ≤ 56 * d.W.CW * d.W.Cvth * ((tiltScaleAt d.pd d.j) *
      (BlendTrackReadback.frakSAt d.pd d.j)) *
      (17 / 16 / ((sigAt d.pd (d.j - 1)) * (tiltScaleAt d.pd d.j)))
          := mul_le_mul hf hiG (by positivity) (by positivity)
  have e1 : 56 * d.W.CW * d.W.Cvth * ((tiltScaleAt d.pd d.j) *
      (BlendTrackReadback.frakSAt d.pd d.j)) * (17 / 16 / ((sigAt d.pd (d.j - 1)) *
      (tiltScaleAt d.pd d.j))) =
      119 / 2 * d.W.CW * d.W.Cvth * ((BlendTrackReadback.frakSAt d.pd d.j) /
          (sigAt d.pd (d.j - 1))) := by grind
  rw [e1] at h1
  have h2 : ((BlendTiltPrevRate.phiPrevForcingB d.cG d.cB d.pd d.j)
      * (1 / ((setupAt d.pd d.j).inp.Gam)) * Real.exp 1) ≤ 119 / 2 * d.W.CW * d.W.Cvth
      * ((BlendTrackReadback.frakSAt d.pd d.j) / (sigAt d.pd (d.j - 1))) * Real.exp 1 :=
    mul_le_mul_of_nonneg_right h1 he0.le
  have hp : 0 ≤ d.W.CW * d.W.Cvth * ((BlendTrackReadback.frakSAt d.pd d.j) /
      (sigAt d.pd (d.j - 1))) := by positivity
  nlinarith [h2, mul_le_mul_of_nonneg_left he hp]

/-- In standing at `j ≥ 2`, the sharp vorticity is at most `259 CW Cvth frakSAt / tiltScale`. -/
theorem OmSharp_le_sharp (d : Leaves.LeafData) (hst : Leaves.GenStanding d) (hj2 : 2 ≤ d.j) :
    ((1 + d.cB.carried.aPrevTolA) * (sigAt d.pd (d.j - 1)) ^ 2
        * ((BlendTiltPrevRate.phiPrevForcingB d.cG d.cB d.pd d.j)
        * (1 / ((setupAt d.pd d.j).inp.Gam)) * Real.exp 1) * (1 / ((setupAt d.pd d.j).inp.Gam)))
        ≤ 259 * d.W.CW * d.W.Cvth * ((BlendTrackReadback.frakSAt d.pd d.j) /
        (tiltScaleAt d.pd d.j)) := by
  obtain ⟨hΦ0, -, -, -⟩ := PhiSharp_le d hst hj2
  have hΦ := PhiSharp_le_sharp d hst hj2
  have hiG := inv_Gam_le_sharp d hst
  have hG : 0 < ((setupAt d.pd d.j).inp.Gam) := by
    rw [InitBSFactsBOfStanding.Gam_eq]; exact hst.sched.Gam_pos
  have hσ : 0 < (sigAt d.pd (d.j - 1))
      := InitBSFactsBOfStanding.sigAt_prev_pos d hst.toSubStanding
  have hs : 0 < (tiltScaleAt d.pd d.j) := by
    rw [tiltScaleAt_eq_tiltAlong]; exact (tilt_window d hst (d.j + 1) (by omega) le_rfl).1
  have hfr := frakSAt_pos d hst hj2
  have hCW : 1 ≤ d.W.CW := by have := hst.hW.CW_gt; have := hst.hW.vbar_gt; linarith
  have hCv := hst.hW.Cvth_gt
  obtain ⟨_, haH, -, -, -⟩ := carried_tol_window d hst
  have h1 : (1 + d.cB.carried.aPrevTolA) * (sigAt d.pd (d.j - 1)) ^ 2 ≤ 3 / 2 *
      (sigAt d.pd (d.j - 1)) ^ 2 := by nlinarith
  have h2 : ((BlendTiltPrevRate.phiPrevForcingB d.cG d.cB d.pd d.j)
      * (1 / ((setupAt d.pd d.j).inp.Gam)) * Real.exp 1) * (1 / ((setupAt d.pd d.j).inp.Gam))
      ≤ 162 * d.W.CW * d.W.Cvth * ((BlendTrackReadback.frakSAt d.pd d.j) / (sigAt d.pd (d.j - 1))) *
      (17 / 16 / ((sigAt d.pd (d.j - 1)) * (tiltScaleAt d.pd d.j)))
          := mul_le_mul hΦ hiG (by positivity) (by positivity)
  calc ((1 + d.cB.carried.aPrevTolA) * (sigAt d.pd (d.j - 1)) ^ 2
      * ((BlendTiltPrevRate.phiPrevForcingB d.cG d.cB d.pd d.j)
      * (1 / ((setupAt d.pd d.j).inp.Gam)) * Real.exp 1) * (1 / ((setupAt d.pd d.j).inp.Gam)))
      = (1 + d.cB.carried.aPrevTolA) * (sigAt d.pd (d.j - 1)) ^ 2
      * (((BlendTiltPrevRate.phiPrevForcingB d.cG d.cB d.pd d.j)
      * (1 / ((setupAt d.pd d.j).inp.Gam)) * Real.exp 1) * (1 / ((setupAt d.pd d.j).inp.Gam)))
      := by ring
    _ ≤ (3 / 2 * (sigAt d.pd (d.j - 1)) ^ 2) * (162 * d.W.CW * d.W.Cvth
        * ((BlendTrackReadback.frakSAt d.pd d.j) / (sigAt d.pd (d.j - 1))) *
        (17 / 16 / ((sigAt d.pd (d.j - 1)) * (tiltScaleAt d.pd d.j)))) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 4131 / 16 * d.W.CW * d.W.Cvth * ((BlendTrackReadback.frakSAt d.pd d.j) /
        (tiltScaleAt d.pd d.j)) := by field_simp; norm_num
    _ ≤ 259 * d.W.CW * d.W.Cvth * ((BlendTrackReadback.frakSAt d.pd d.j) /
        (tiltScaleAt d.pd d.j)) := by
        have : 0 ≤ d.W.CW * d.W.Cvth * ((BlendTrackReadback.frakSAt d.pd d.j) /
            (tiltScaleAt d.pd d.j)) := by positivity
        nlinarith

/-- `PhiSharp` unfolded: the tilt forcing times `e / Gam`. -/
private theorem PhiSharp_eq (d : Leaves.LeafData) :
    (BlendParentSharp.PhiSharp d.cG d.cB d.pd d.j)
        = BlendTiltPrevRate.phiPrevForcingB d.cG d.cB d.pd d.j *
      (1 / (setupAt d.pd d.j).inp.Gam) * Real.exp 1 := rfl

/-- `OmSharp` unfolded: `(1 + aPrevTolA) sigma (j - 1)^2 PhiSharp / Gam`. -/
private theorem OmSharp_eq (d : Leaves.LeafData) :
    (BlendParentSharp.OmSharp d.cG d.cB d.pd d.j) = (1 + d.cB.carried.aPrevTolA) *
        (sigAt d.pd (d.j - 1)) ^ 2 * (BlendParentSharp.PhiSharp d.cG d.cB d.pd d.j) *
      (1 / (setupAt d.pd d.j).inp.Gam) := rfl

/-- In standing at `j ≥ 2`, the sum over the older layers in the feedback difference cap at
`PhiSharp` is at most `3 vthTopCap` times the older vorticity bound against the sums of `sigAt`
and of `sigAt` times the older tilt sum. -/
private theorem oldLayers_feedback_le (d : Leaves.LeafData) (hst : Leaves.GenStanding d)
    (hj2 : 2 ≤ d.j) :
    (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        (BlendRates.omOldAbsB d.cB) * sigAt d.pd q
            * ((BlendParentSharp.PhiSharp d.cG d.cB d.pd d.j)
            + BlendRates.oldTiltSumB d.cB d.pd d.j q) *
          ((BlendCaps.vthTopCap d.cG d.cB d.pd d.j) /
              (Real.cos (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j))
              + BlendRates.oldTiltSumB d.cB d.pd d.j q
              * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) /
                ((Real.cos (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j)) *
                  Real.cos (BlendParentSharp.PhiSharp d.cG d.cB d.pd d.j)))
        else 0) ≤
      3 * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) * ((BlendRates.omOldAbsB d.cB) *
          (BlendParentSharp.PhiSharp d.cG d.cB d.pd d.j) * (∑ q : Fin (d.j
          + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0) + (BlendRates.omOldAbsB d.cB)
          * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        sigAt d.pd q.val * BlendRates.oldTiltSumB d.cB d.pd d.j q else 0)) := by
  obtain ⟨hω0, hω⟩ := omOldAbsB_le d hst
  obtain ⟨hε16, hs0, hsε, hVlo, hVhi⟩ := cap_window d hst
  obtain ⟨hsin, hcH⟩ := topTilt_window d hst
  obtain ⟨hΦ0, hΦ, hΦ8, hcΦ⟩ := PhiSharp_le d hst hj2
  rw [← PhiSharp_eq] at hΦ0 hΦ hΦ8 hcΦ
  have htiny := CW_Cvth_sq_eps_le d hst
  have hεs := hst.hεs
  have hCW : 1 ≤ d.W.CW := by have := hst.hW.CW_gt; have := hst.hW.vbar_gt; linarith
  have hCv := hst.hW.Cvth_gt
  have hV0 : 0 ≤ (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) := hs0.trans hVlo
  have hcH0 : 0 < (Real.cos (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j)) := by linarith
  have hcΦ0 : 0 < Real.cos (BlendParentSharp.PhiSharp d.cG d.cB d.pd d.j) := by linarith
  have hCWCvε : d.W.CW * d.W.Cvth * d.epsS ≤ 1 / 65536 := by
    have hc2 : d.W.Cvth ≤ d.W.Cvth ^ 2 := by nlinarith
    have : d.W.CW * d.W.Cvth ≤ d.W.CW * d.W.Cvth ^ 2 := mul_le_mul_of_nonneg_left hc2 (by linarith)
    nlinarith
  have hCvε : d.W.Cvth * d.epsS ≤ 1 / 65536 := by
    have h := le_mul_of_one_le_left (show 0 ≤ d.W.Cvth * d.epsS by positivity) hCW
    have e : d.W.CW * (d.W.Cvth * d.epsS) = d.W.CW * d.W.Cvth * d.epsS := by ring
    linarith
  have hbr : ∀ q : Fin (d.j + 1), q < prevIdx d.j →
      (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) /
          (Real.cos (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j))
          + BlendRates.oldTiltSumB d.cB d.pd d.j q
          * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) /
            ((Real.cos (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j)) *
              Real.cos (BlendParentSharp.PhiSharp d.cG d.cB d.pd d.j)) ≤
        3 * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) := by
    intro q hq
    obtain ⟨hT0, hT, hsq⟩ := oldTiltSumB_le d hst q (by
      have := Fin.lt_def.1 hq; simp [prevIdx] at this; omega)
    have hT1 : BlendRates.oldTiltSumB d.cB d.pd d.j q ≤ 1 / 4 := by
      have h := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 5 / 2 * d.W.Cvth by positivity)
      have e : 5 / 2 * d.W.Cvth * d.epsS = 5 / 2 * (d.W.Cvth * d.epsS) := by ring
      linarith
    have h1 : (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) /
        (Real.cos (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j)) ≤ 2
        * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) := by
      rw [div_le_iff₀ hcH0]
      have := mul_le_mul_of_nonneg_left hcH hV0
      linarith
    have h2 : BlendRates.oldTiltSumB d.cB d.pd d.j q
        * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) /
            ((Real.cos (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j)) *
              Real.cos (BlendParentSharp.PhiSharp d.cG d.cB d.pd d.j)) ≤
          (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) := by
      rw [div_le_iff₀ (mul_pos hcH0 hcΦ0)]
      have hcc : 1 / 2 * (1 / 2) ≤
          (Real.cos (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j)) * Real.cos
          (BlendParentSharp.PhiSharp d.cG d.cB d.pd d.j) :=
        mul_le_mul hcH hcΦ (by norm_num) hcH0.le
      have h3 : BlendRates.oldTiltSumB d.cB d.pd d.j q * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)
          ≤ 1 / 4 * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) :=
        mul_le_mul_of_nonneg_right hT1 hV0
      have h4 : 1 / 4 * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)
          ≤ (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)
          * ((Real.cos (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j)) * Real.cos
          (BlendParentSharp.PhiSharp d.cG d.cB d.pd d.j)) := by
        have := mul_le_mul_of_nonneg_left hcc hV0
        linarith
      linarith
    linarith
  have hrhs : 3 * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) * ((BlendRates.omOldAbsB d.cB) *
      (BlendParentSharp.PhiSharp d.cG d.cB d.pd d.j) * (∑ q : Fin (d.j
      + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0) + (BlendRates.omOldAbsB d.cB)
      * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
      sigAt d.pd q.val * BlendRates.oldTiltSumB d.cB d.pd d.j q else 0)) =
      ∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        (BlendRates.omOldAbsB d.cB) * sigAt d.pd q
            * ((BlendParentSharp.PhiSharp d.cG d.cB d.pd d.j)
            + BlendRates.oldTiltSumB d.cB d.pd d.j q) * (3
            * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j)) else 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hq : q < prevIdx d.j
    · rw [ite_eq_left hq, ite_eq_left hq, ite_eq_left hq]; ring
    · rw [ite_eq_right hq, ite_eq_right hq, ite_eq_right hq]; ring
  rw [hrhs]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  by_cases hq : q < prevIdx d.j
  · rw [ite_eq_left hq, ite_eq_left hq]
    have hσq : 0 ≤ sigAt d.pd q := by
      rw [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq];
          exact (hst.hH.sigma_pos _ (by
        omega)).le
    have hT0 := (oldTiltSumB_le d hst q (by
      have := Fin.lt_def.1 hq; simp [prevIdx] at this; omega)).1
    exact mul_le_mul_of_nonneg_left (hbr q hq) (by positivity)
  · rw [ite_eq_right hq, ite_eq_right hq]

/-- Line B in standing at `j ≥ 2`: the feedback difference cap at `OmSharp` and `PhiSharp`, divided
by the sine of the lowest top tilt, is at most `kLogCoef frakSAt j`. -/
theorem line_b_of_standing (d : Leaves.LeafData) (hst : Leaves.GenStanding d) (hj2 : 2 ≤ d.j) :
    BlendReadings.feedbackDiffCapWith d.cG d.cB d.pd d.j
        (BlendParentSharp.OmSharp d.cG d.cB d.pd d.j)
        (BlendParentSharp.PhiSharp d.cG d.cB d.pd d.j) /
        Real.sin (BlendReadings.phiTopLoBlend d.cG d.cB d.pd d.j) ≤
      d.L.kLogCoef * (BlendTrackReadback.frakSAt d.pd d.j) := by
  obtain ⟨hω0, hω⟩ := omOldAbsB_le d hst
  obtain ⟨hε16, hs0, hsε, hVlo, hVhi⟩ := cap_window d hst
  obtain ⟨hsin, hcH⟩ := topTilt_window d hst
  obtain ⟨hΦ0, hΦ, hΦ8, hcΦ⟩ := PhiSharp_le d hst hj2
  obtain ⟨hW0, hW⟩ := OmSharp_le d hst hj2
  rw [← PhiSharp_eq] at hΦ0 hΦ hΦ8 hcΦ
  rw [← PhiSharp_eq, ← OmSharp_eq] at hW0 hW
  have hB := sum_sig_prev_le d hst hj2
  have hσppε := sig_pp_le_eps_sig d hst hj2
  have hfrε := frakSAt_le_eps_s_sig d hst hj2
  have htiny := CW_Cvth_sq_eps_le d hst
  have hdom := hst.hDom.kLogCoef_dom
  have hεs := hst.hεs
  have hfr := frakSAt_pos d hst hj2
  have hσ : 0 < (sigAt d.pd (d.j - 1))
      := InitBSFactsBOfStanding.sigAt_prev_pos d hst.toSubStanding
  have hs : 0 < (tiltScaleAt d.pd d.j) := by
    rw [tiltScaleAt_eq_tiltAlong]; exact (tilt_window d hst (d.j + 1) (by omega) le_rfl).1
  have hCW : 1 ≤ d.W.CW := by have := hst.hW.CW_gt; have := hst.hW.vbar_gt; linarith
  have hCv := hst.hW.Cvth_gt
  have hV0 : 0 ≤ (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) := hs0.trans hVlo
  have hB0 : 0 ≤ (∑ q : Fin (d.j + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0) := by
    refine Finset.sum_nonneg fun q _ ↦ ?_
    split_ifs with hq
    · rw [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq]; exact
        (hst.hH.sigma_pos _ (by
        omega)).le
    · exact le_rfl
  have hcH0 : 0 < (Real.cos (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j)) := by linarith
  have hCWCvε : d.W.CW * d.W.Cvth * d.epsS ≤ 1 / 65536 := by
    have hc2 : d.W.Cvth ≤ d.W.Cvth ^ 2 := by nlinarith
    have : d.W.CW * d.W.Cvth ≤ d.W.CW * d.W.Cvth ^ 2 := mul_le_mul_of_nonneg_left hc2 (by linarith)
    nlinarith
  have hsum := oldLayers_feedback_le d hst hj2
  have hP1 : 3 * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) * ((BlendRates.omOldAbsB d.cB) *
      (BlendParentSharp.PhiSharp d.cG d.cB d.pd d.j) * (∑ q : Fin (d.j
      + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0)) ≤ 1910 * d.W.CW * d.W.Cvth
      * (d.W.CW * d.epsS) * ((tiltScaleAt d.pd d.j) * (BlendTrackReadback.frakSAt d.pd d.j)) := by
    have h1 : (BlendRates.omOldAbsB d.cB) * (BlendParentSharp.PhiSharp d.cG d.cB d.pd d.j)
        * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0) ≤ (2 * d.W.CW)
        * (191 * d.W.CW * d.W.Cvth * ((BlendTrackReadback.frakSAt d.pd d.j) /
        (sigAt d.pd (d.j - 1)))) *
        (4 / 3 * (sigAt d.pd (d.j - 2))) := by
      exact mul_le_mul (mul_le_mul hω hΦ hΦ0 (by positivity)) hB hB0 (by positivity)
    have h2 : (BlendTrackReadback.frakSAt d.pd d.j) / (sigAt d.pd (d.j - 1)) *
        (sigAt d.pd (d.j - 2)) ≤ d.epsS * (BlendTrackReadback.frakSAt d.pd d.j) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hσ]
      have := mul_le_mul_of_nonneg_left hσppε hfr.le
      linarith
    have h3 : 3 * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) ≤ 15 / 4 * (tiltScaleAt d.pd d.j)
        := by linarith
    calc 3 * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) * ((BlendRates.omOldAbsB d.cB) *
        (BlendParentSharp.PhiSharp d.cG d.cB d.pd d.j) * (∑ q : Fin (d.j
        + 1), if q < prevIdx d.j then sigAt d.pd q.val else 0))
        ≤ (15 / 4 * (tiltScaleAt d.pd d.j)) * ((2 * d.W.CW) * (191 * d.W.CW * d.W.Cvth
            * ((BlendTrackReadback.frakSAt d.pd d.j) / (sigAt d.pd (d.j - 1)))) *
            (4 / 3 * (sigAt d.pd (d.j - 2)))) :=
          mul_le_mul h3 h1 (mul_nonneg (mul_nonneg hω0 hΦ0) hB0) (by positivity)
      _ = 1910 * d.W.CW * d.W.Cvth * d.W.CW * (tiltScaleAt d.pd d.j)
          * ((BlendTrackReadback.frakSAt d.pd d.j) / (sigAt d.pd (d.j - 1)) *
          (sigAt d.pd (d.j - 2))) := by ring
      _ ≤ 1910 * d.W.CW * d.W.Cvth * d.W.CW * (tiltScaleAt d.pd d.j) * (d.epsS *
          (BlendTrackReadback.frakSAt d.pd d.j)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 1910 * d.W.CW * d.W.Cvth * (d.W.CW * d.epsS) * ((tiltScaleAt d.pd d.j) *
          (BlendTrackReadback.frakSAt d.pd d.j)) := by ring
  have hP2 : 3 * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) * ((BlendRates.omOldAbsB d.cB)
      * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        sigAt d.pd q.val * BlendRates.oldTiltSumB d.cB d.pd d.j q else 0))
            ≤ 75 / 2 * d.W.CW * d.W.Cvth * ((tiltScaleAt d.pd d.j) *
            (BlendTrackReadback.frakSAt d.pd d.j)) := by
    obtain ⟨hXA0, hXA, -, -⟩ := omA_omVB_le d hst hj2
    have h3 : 3 * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) ≤ 15 / 4 * (tiltScaleAt d.pd d.j)
        := by linarith
    calc 3 * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) * ((BlendRates.omOldAbsB d.cB)
        * (∑ q : Fin (d.j + 1), if q < prevIdx d.j then
        sigAt d.pd q.val * BlendRates.oldTiltSumB d.cB d.pd d.j q else 0)) ≤ (15 / 4 *
            (tiltScaleAt d.pd d.j)) * (10 * d.W.CW * d.W.Cvth *
            (BlendTrackReadback.frakSAt d.pd d.j)) :=
          mul_le_mul h3 hXA hXA0 (by positivity)
      _ = 75 / 2 * d.W.CW * d.W.Cvth * ((tiltScaleAt d.pd d.j) *
          (BlendTrackReadback.frakSAt d.pd d.j)) := by ring
  have hP3 : (BlendParentSharp.OmSharp d.cG d.cB d.pd d.j) *
      (BlendParentSharp.PhiSharp d.cG d.cB d.pd d.j)
      * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) /
      (Real.cos (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j)) ≤
      229200 * d.W.CW * d.W.Cvth * (d.W.CW * d.W.Cvth * d.epsS) * ((tiltScaleAt d.pd d.j) *
          (BlendTrackReadback.frakSAt d.pd d.j)) := by
    rw [div_le_iff₀ hcH0]
    have h1 : (BlendParentSharp.OmSharp d.cG d.cB d.pd d.j) *
        (BlendParentSharp.PhiSharp d.cG d.cB d.pd d.j)
        * (BlendCaps.vthTopCap d.cG d.cB d.pd d.j) ≤ (480 * d.W.CW * d.W.Cvth
        * ((BlendTrackReadback.frakSAt d.pd d.j) / (tiltScaleAt d.pd d.j))) *
        (191 * d.W.CW * d.W.Cvth * ((BlendTrackReadback.frakSAt d.pd d.j) /
            (sigAt d.pd (d.j - 1)))) * (5 / 4 * (tiltScaleAt d.pd d.j)) :=
      mul_le_mul (mul_le_mul hW hΦ hΦ0 (by positivity)) hVhi hV0 (by positivity)
    have hratio : (BlendTrackReadback.frakSAt d.pd d.j) / (sigAt d.pd (d.j - 1)) ≤ d.epsS *
        (tiltScaleAt d.pd d.j) := by
      rw [div_le_iff₀ hσ]
      have e0 : d.epsS * (tiltScaleAt d.pd d.j) * (sigAt d.pd (d.j - 1)) = d.epsS
          * ((tiltScaleAt d.pd d.j) * (sigAt d.pd (d.j - 1))) := by ring
      rw [e0]; exact hfrε
    have e : (480 * d.W.CW * d.W.Cvth * ((BlendTrackReadback.frakSAt d.pd d.j) /
        (tiltScaleAt d.pd d.j))) *
        (191 * d.W.CW * d.W.Cvth * ((BlendTrackReadback.frakSAt d.pd d.j) /
            (sigAt d.pd (d.j - 1)))) * (5 / 4 * (tiltScaleAt d.pd d.j)) =
        114600 * d.W.CW * d.W.Cvth * (d.W.CW * d.W.Cvth) * (BlendTrackReadback.frakSAt d.pd d.j)
            * ((BlendTrackReadback.frakSAt d.pd d.j) / (sigAt d.pd (d.j - 1))) := by grind
    rw [e] at h1
    have h2 : 114600 * d.W.CW * d.W.Cvth * (d.W.CW * d.W.Cvth) *
        (BlendTrackReadback.frakSAt d.pd d.j) * ((BlendTrackReadback.frakSAt d.pd d.j) /
        (sigAt d.pd (d.j - 1))) ≤
        114600 * d.W.CW * d.W.Cvth * (d.W.CW * d.W.Cvth) * (BlendTrackReadback.frakSAt d.pd d.j)
            * (d.epsS * (tiltScaleAt d.pd d.j)) :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    have e2 : 114600 * d.W.CW * d.W.Cvth * (d.W.CW * d.W.Cvth) *
        (BlendTrackReadback.frakSAt d.pd d.j) * (d.epsS * (tiltScaleAt d.pd d.j)) =
        114600 * (d.W.CW * d.W.Cvth * (d.W.CW * d.W.Cvth * d.epsS) * ((tiltScaleAt d.pd d.j) *
            (BlendTrackReadback.frakSAt d.pd d.j))) := by ring
    have hY : 0 ≤ d.W.CW * d.W.Cvth * (d.W.CW * d.W.Cvth * d.epsS) * ((tiltScaleAt d.pd d.j) *
        (BlendTrackReadback.frakSAt d.pd d.j)) := by positivity
    have h3 := mul_le_mul_of_nonneg_left hcH hY
    have e3 : 229200 * d.W.CW * d.W.Cvth * (d.W.CW * d.W.Cvth * d.epsS)
        * ((tiltScaleAt d.pd d.j) * (BlendTrackReadback.frakSAt d.pd d.j)) *
        (Real.cos (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j)) =
        229200 * ((d.W.CW * d.W.Cvth * (d.W.CW * d.W.Cvth * d.epsS) * ((tiltScaleAt d.pd d.j) *
            (BlendTrackReadback.frakSAt d.pd d.j))) *
            (Real.cos (BlendReadings.phiTopHiBlend d.cG d.cB d.pd d.j))) := by ring
    rw [e3]
    linarith [h1, h2, e2, h3]
  have hN : BlendReadings.feedbackDiffCapWith d.cG d.cB d.pd d.j
      (BlendParentSharp.OmSharp d.cG d.cB d.pd d.j) (BlendParentSharp.PhiSharp d.cG d.cB d.pd d.j) ≤
      42 * d.W.CW * d.W.Cvth * ((tiltScaleAt d.pd d.j) * (BlendTrackReadback.frakSAt d.pd d.j))
          := by
    have h0 : 0 ≤ d.W.CW * d.W.Cvth := by positivity
    have hCWε : d.W.CW * d.epsS ≤ 1 / 65536 := by
      have h := le_mul_of_one_le_left (show 0 ≤ d.W.CW * d.epsS by positivity) hCv.le
      have e : d.W.Cvth * (d.W.CW * d.epsS) = d.W.CW * d.W.Cvth * d.epsS := by ring
      linarith
    have hq1 : 1910 * d.W.CW * d.W.Cvth * (d.W.CW * d.epsS) ≤ 1910 / 65536 * (d.W.CW * d.W.Cvth)
        := by
      have := mul_le_mul_of_nonneg_left hCWε h0; linarith only [this]
    have hq2 : 229200 * d.W.CW * d.W.Cvth * (d.W.CW * d.W.Cvth * d.epsS) ≤
        229200 / 65536 * (d.W.CW * d.W.Cvth) := by
      have := mul_le_mul_of_nonneg_left hCWCvε h0; linarith only [this]
    have hsf : 0 ≤ (tiltScaleAt d.pd d.j) * (BlendTrackReadback.frakSAt d.pd d.j) := by positivity
    have hq1' := mul_le_mul_of_nonneg_right hq1 hsf
    have hq2' := mul_le_mul_of_nonneg_right hq2 hsf
    have hCsf : 0 ≤ d.W.CW * d.W.Cvth * ((tiltScaleAt d.pd d.j) *
        (BlendTrackReadback.frakSAt d.pd d.j)) := by positivity
    unfold BlendReadings.feedbackDiffCapWith
    linarith only [hsum, hP1, hP2, hP3, hq1', hq2', hCsf]
  have hsin0 : 0 < Real.sin (BlendReadings.phiTopLoBlend d.cG d.cB d.pd d.j) := by linarith
  rw [div_le_iff₀ hsin0]
  have hK : 105 * d.W.CW * d.W.Cvth ≤ d.L.kLogCoef := by
    have hc2 : d.W.Cvth ≤ d.W.Cvth ^ 2 := by nlinarith only [hCv]
    have hCW0 : 0 ≤ d.W.CW := by linarith only [hCW]
    have h := mul_le_mul_of_nonneg_left hc2 hCW0
    have h0 : 0 ≤ d.W.CW * d.W.Cvth := by positivity
    linarith only [h, hdom, h0]
  have hsf : 0 ≤ (tiltScaleAt d.pd d.j) * (BlendTrackReadback.frakSAt d.pd d.j) := by positivity
  have h1 : 42 * d.W.CW * d.W.Cvth * ((tiltScaleAt d.pd d.j) *
      (BlendTrackReadback.frakSAt d.pd d.j)) ≤
      d.L.kLogCoef * (BlendTrackReadback.frakSAt d.pd d.j) * (2 / 5 * (tiltScaleAt d.pd d.j)) := by
    have h := mul_le_mul_of_nonneg_right hK hsf
    have e : d.L.kLogCoef * (BlendTrackReadback.frakSAt d.pd d.j) * (2 / 5 *
        (tiltScaleAt d.pd d.j)) = 2 / 5 * (d.L.kLogCoef * ((tiltScaleAt d.pd d.j) *
        (BlendTrackReadback.frakSAt d.pd d.j))) := by linarith
    rw [e]
    linarith only [h, hsf,
      mul_nonneg (mul_nonneg (zero_le_one.trans hCW) (zero_le_one.trans hCv.le)) hsf]
  have h2 : d.L.kLogCoef * (BlendTrackReadback.frakSAt d.pd d.j) * (2 / 5 *
      (tiltScaleAt d.pd d.j)) ≤
      d.L.kLogCoef *
          (BlendTrackReadback.frakSAt d.pd d.j)
              * Real.sin (BlendReadings.phiTopLoBlend d.cG d.cB d.pd d.j) :=
    mul_le_mul_of_nonneg_left hsin (by have := hst.hL.kLogCoef_pos; positivity)
  linarith only [hN, h1, h2]

end AffineCore.Skeleton.StageAux.RateSharpSched
