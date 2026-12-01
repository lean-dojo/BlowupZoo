/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Real.Pi.Bounds

public import AffineCore.Skeleton.Leaves.ConstsOfLetters
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Residual budgets for the slope at planting

Arithmetic on the letters behind the window of the growing-mode slope `ustar` of a new layer at its
planting, `Us0OfLetters.us0_window_ofLetters`. The tolerance of the previous amplitude, the drift of
the growth and the forcing of the old layers, `π/2 · εs (3 + 2 kAmpHold εs)`, must add up to at most
`dev / 4 ≤ 1/2` with `dev ≥ 4 kGyr εs` (`us0_linear`), and `us0_linear_ofLetters` gives this for
`dev = 4 kGyr εs` under the smallness of `εs`. `seedClamp_side` is the clamp on the seed of the
blend boxes.
-/

public section

noncomputable section

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace SteerDataResiduals

open StageAnalysis

/-- If `kAmpHold εs ≤ 1/4`, the forcing term `π/2 · εs (3 + 2 kAmpHold εs)` is at most `6 εs`. -/
theorem forcing_le (L : StageLetters) {εs : ℝ} (hεs : 0 ≤ εs) (hAmp : L.kAmpHold * εs ≤ 1 / 4) :
    Real.pi / 2 * (εs * (3 + 2 * (L.kAmpHold * εs))) ≤ 6 * εs := by
  have hπ := Real.pi_lt_d2
  have h1 : 3 + 2 * (L.kAmpHold * εs) ≤ 7 / 2 := by linarith
  have h2 : εs * (3 + 2 * (L.kAmpHold * εs)) ≤ εs * (7 / 2) := mul_le_mul_of_nonneg_left h1 hεs
  nlinarith [Real.pi_pos.le]

/-- The residual budget of the planting slope. With `kEpsA + 2 kGrowthDrift + 16 ≤ kGyr`,
`kGyr εs ≤ 1/2`, `kClock + 4 kRhoIncr ≤ kEpsA`, `kAmpHold εs ≤ 1/4` and `4 kGyr εs ≤ dev ≤ 4`, the
three residuals (previous amplitude tolerance, growth drift and forcing) are nonnegative, the
forcing alone is at most `dev / 4`, their sum is at most `dev / 4` and at most `1/2`, and
`0 ≤ dev / 4 ≤ 1`. -/
theorem us0_linear (L : StageLetters) (hL : L.Valid) {εs dev : ℝ} (hεs : 0 ≤ εs)
    (hGyrDom : L.kEpsA + 2 * L.kGrowthDrift + 16 ≤ L.kGyr) (hGyrSmall : L.kGyr * εs ≤ 1 / 2)
    (hEpsA : L.kClock + 4 * L.kRhoIncr ≤ L.kEpsA) (hAmp : L.kAmpHold * εs ≤ 1 / 4)
    (hdev : 4 * L.kGyr * εs ≤ dev) (hdev4 : dev ≤ 4) :
    0 ≤ dev / 4 ∧ 0 ≤ Real.pi / 2 * (εs * (3 + 2 * (L.kAmpHold * εs))) ∧
    0 ≤ BoxesGeneric.growthAPrevTol L εs ∧ 0 ≤ (1 - (1 - L.kGrowthDrift * εs)) * (Real.pi / 2) ∧
    Real.pi / 2 * (εs * (3 + 2 * (L.kAmpHold * εs))) ≤ dev / 4 ∧
    BoxesGeneric.growthAPrevTol L εs + (1 - (1 - L.kGrowthDrift * εs)) * (Real.pi / 2) +
        Real.pi / 2 * (εs * (3 + 2 * (L.kAmpHold * εs))) ≤ dev / 4 ∧
    BoxesGeneric.growthAPrevTol L εs + (1 - (1 - L.kGrowthDrift * εs)) * (Real.pi / 2) +
        Real.pi / 2 * (εs * (3 + 2 * (L.kAmpHold * εs))) ≤ 1 / 2 ∧
    dev / 4 ≤ 1 := by
  have hπ := Real.pi_lt_d2
  have hAmp0 := hL.kAmpHold_pos
  have hCl0 := hL.kClock_pos
  have hRh0 := hL.kRhoIncr_pos
  have hGD0 := hL.kGrowthDrift_pos
  have hGy0 := hL.kGyr_pos
  have hb := forcing_le L hεs hAmp
  have hb0 : 0 ≤ Real.pi / 2 * (εs * (3 + 2 * (L.kAmpHold * εs))) := by positivity
  have hc : BoxesGeneric.growthAPrevTol L εs ≤ L.kEpsA * εs := by
    unfold BoxesGeneric.growthAPrevTol
    exact mul_le_mul_of_nonneg_right hEpsA hεs
  have hc0 : 0 ≤ BoxesGeneric.growthAPrevTol L εs := by
    unfold BoxesGeneric.growthAPrevTol
    positivity
  have hd : (1 - (1 - L.kGrowthDrift * εs)) * (Real.pi / 2) ≤ 2 * (L.kGrowthDrift * εs) := by
    have : (1 - (1 - L.kGrowthDrift * εs)) = L.kGrowthDrift * εs := by ring
    rw [this]
    nlinarith [mul_nonneg hGD0.le hεs]
  have hd0 : 0 ≤ (1 - (1 - L.kGrowthDrift * εs)) * (Real.pi / 2) := by
    have : (1 - (1 - L.kGrowthDrift * εs)) = L.kGrowthDrift * εs := by ring
    rw [this]
    positivity
  have hsum : BoxesGeneric.growthAPrevTol L εs + (1 - (1 - L.kGrowthDrift * εs)) * (Real.pi / 2) +
      Real.pi / 2 * (εs * (3 + 2 * (L.kAmpHold * εs))) ≤ L.kGyr * εs := by nlinarith
  have ha : L.kGyr * εs ≤ dev / 4 := by linarith
  refine ⟨by linarith [mul_nonneg hGy0.le hεs], hb0, hc0, hd0, ?_, hsum.trans ha,
      hsum.trans hGyrSmall, by linarith⟩
  have h16 : 6 * εs ≤ L.kGyr * εs := by nlinarith
  exact hb.trans (h16.trans ha)

/-- `e^{-1/εs} ≤ 2 pTopLoR` for the blend constants `ofLetters`, whose `pTopLoR` is `1`. -/
theorem seedClamp_side (W : StageWindows) (L : StageLetters) (ε : ℝ) {εs : ℝ} (hεs : 0 < εs) :
    Real.exp (-(1 / εs)) ≤ 2 * (BoxesGeneric.BlendBoxConsts.ofLetters W L ε εs).pTopLoR := by
  change Real.exp (-(1 / εs)) ≤ 2 * 1
  have h : Real.exp (-(1 / εs)) ≤ 1 := Real.exp_le_one_iff.2 (by cas)
  linarith

/-- The budget of `us0_linear` with `dev = 4 kGyr εs`, for valid dominating letters and `εs` small
enough. -/
theorem us0_linear_ofLetters (W : StageWindows) (L : StageLetters) (P : DesignParams) {ε εs : ℝ}
    (hW : W.Valid) (hL : L.Valid) (hDom : L.Dominates W P)
    (hεle : ε ≤ min (min (1 / 4) P.sStar) W.Ctl)
    (hεs : 0 < εs) (hsmall : SmallEnough W L P ε εs) :
    0 ≤ 4 * L.kGyr * εs / 4 ∧ 0 ≤ Real.pi / 2 * (εs * (3 + 2 * (L.kAmpHold * εs))) ∧
    0 ≤ BoxesGeneric.growthAPrevTol L εs ∧ 0 ≤ (1 - (1 - L.kGrowthDrift * εs)) * (Real.pi / 2) ∧
    Real.pi / 2 * (εs * (3 + 2 * (L.kAmpHold * εs))) ≤ 4 * L.kGyr * εs / 4 ∧
    BoxesGeneric.growthAPrevTol L εs + (1 - (1 - L.kGrowthDrift * εs)) * (Real.pi / 2) +
        Real.pi / 2 * (εs * (3 + 2 * (L.kAmpHold * εs))) ≤ 4 * L.kGyr * εs / 4 ∧
    BoxesGeneric.growthAPrevTol L εs + (1 - (1 - L.kGrowthDrift * εs)) * (Real.pi / 2) +
        Real.pi / 2 * (εs * (3 + 2 * (L.kAmpHold * εs))) ≤ 1 / 2 ∧
    4 * L.kGyr * εs / 4 ≤ 1 := by
  have hEpsA : L.kClock + 4 * L.kRhoIncr ≤ L.kEpsA := by
    have h := hDom.kEpsA_dom2
    have hCT : 0 ≤ W.CT := by unfold StageWindows.CT; linarith [hW.CS_gt]
    nlinarith [hL.kARate_pos, hCT]
  have hAmp : L.kAmpHold * εs ≤ 1 / 4 :=
    hsmall.ampHold_eps.trans ((hεle.trans (min_le_left _ _)).trans (min_le_left _ _))
  have hg := hsmall.gyr_small
  exact us0_linear L hL hεs.le hDom.kGyr_dom hg hEpsA hAmp le_rfl (by linarith)

end SteerDataResiduals
end StageAux
end Skeleton
end AffineCore
