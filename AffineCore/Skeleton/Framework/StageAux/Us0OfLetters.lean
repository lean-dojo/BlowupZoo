/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.GrowthPlantingOfHypH
import AffineCore.Skeleton.Framework.StageAux.SteerDataResiduals
import AffineCore.Skeleton.Framework.StageAux.HitsGapResiduals

/-!
# The planted slope from the letters

`us0_window_ofLetters` puts the growing-mode slope `ustar` of a new layer at its planting within the
factor `1 ± kGyr εs` of `N_{j+1} / σ_{j-1}`, for the growth constants built from the letters, and
`us0Facts_ofLetters` packages it as `GrowthAdequate.Us0Facts` with tolerance `4 kGyr εs`. The
residual budget comes from `SteerDataResiduals.us0_linear_ofLetters`, and the two arithmetic lines
turn the residuals into the two sides of the window.
-/

public section

noncomputable section

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Us0OfLetters

open Leaves StageAnalysis GrowthPlanting BoxesGrowth

/-- For `0 ≤ b ≤ a ≤ 1`, `(1 - a)^2 (1 + b) ≤ 1`. -/
theorem us0_lo_line_of_linear {a b : ℝ} (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hba : b ≤ a) :
    (1 - a) ^ 2 * (1 + b) ≤ 1 := by
  have ha0 : 0 ≤ a := by linarith
  have hab : 0 ≤ a * b := mul_nonneg ha0 hb0
  nlinarith [hab, mul_nonneg (sub_nonneg.2 ha1) ha0, mul_nonneg (sub_nonneg.2 ha1) hab]

/-- For nonnegative `a`, `b`, `c`, `d` with `c + d + b ≤ 1/2` and `c + d + b ≤ a`,
`1 ≤ (1 + a)^2 ((1 - c)(1 - d) - b)`. -/
theorem us0_hi_line_of_linear {a b c d : ℝ} (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hd0 : 0 ≤ d)
    (hs : c + d + b ≤ 1 / 2) (hsa : c + d + b ≤ a) :
    1 ≤ (1 + a) ^ 2 * ((1 - c) * (1 - d) - b) := by
  have ha0 : 0 ≤ a := by linarith
  have h1 : 1 - (c + d + b) ≤ (1 - c) * (1 - d) - b := by nlinarith [mul_nonneg hc0 hd0]
  have h2 : 1 + 2 * (c + d + b) ≤ (1 + a) ^ 2 := by nlinarith [hb0, hsa, ha0]
  have h3 : 0 ≤ 1 - (c + d + b) := by linarith
  have h4 : 1 ≤ (1 + 2 * (c + d + b)) * (1 - (c + d + b)) := by nlinarith
  calc (1 : ℝ) ≤ (1 + 2 * (c + d + b)) * (1 - (c + d + b)) := h4
    _ ≤ (1 + a) ^ 2 * (1 - (c + d + b)) := mul_le_mul_of_nonneg_right h2 h3
    _ ≤ (1 + a) ^ 2 * ((1 - c) * (1 - d) - b) := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- In the pre-standing with the growth constants `ofLetters`, valid dominating letters, small `ε`,
the stage index `j` at the planting and the old amplitudes bounded at planting, `ustar` of the new
layer lies between `(1 - kGyr εs)` and `(1 + kGyr εs)` times `N_{j+1} / σ_{j-1}`. -/
private theorem us0_window_ofLetters (d : LeafData) (hst : PreStanding d)
    (hcGeq : d.cG = GrowthBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS)
    (hL : d.L.Valid) (hDom : d.L.Dominates d.W d.P)
    (hεle : d.eps ≤ min (min (1 / 4) d.P.sStar) d.W.Ctl)
    (hidx : Protocol.Readout.stageIndex d.pd (Protocol.Readout.tIn d.pd d.j) = d.j)
    (hOld : OldAmpsAtPlanting d) :
    (1 - 4 * d.L.kGyr * d.epsS / 4) *
      (N d.P d.N1 (d.j + 1) / Protocol.Readout.sigma d.pd (d.j - 1)) ≤
        BoxesGeneric.ustarAt d.pd d.j ∧
      BoxesGeneric.ustarAt d.pd d.j ≤
        (1 + 4 * d.L.kGyr * d.epsS / 4) *
          (N d.P d.N1 (d.j + 1) / Protocol.Readout.sigma d.pd (d.j - 1)) := by
  have hW := hst.hW
  have hεs := hst.hεs
  obtain ⟨ha0, hb0, hc0, hd0, hba, hsa, hs, ha1⟩ :=
    SteerDataResiduals.us0_linear_ofLetters d.W d.L d.P hW hL hDom hεle hεs hst.hsmall
  have eOld : d.cG.box.aOldR = d.L.kAmpHold * d.epsS := by rw [hcGeq]; rfl
  have ePrev : d.cG.box.aPrevR = BoxesGeneric.growthAPrevTol d.L d.epsS := by rw [hcGeq]; rfl
  have eVth : d.cG.box.vthTopLoR = 1 - d.L.kGrowthDrift * d.epsS := by rw [hcGeq]; rfl
  have eTol : d.C.aTolLand = d.L.kClock * d.epsS := by rw [hst.hCdef]; rfl
  have eZ2 : d.C.zeta2Floor = d.W.zeta2Lo := by rw [hst.hCdef]; rfl
  have hTol : d.C.aTolLand ≤ d.cG.box.aPrevR := by
    rw [eTol, ePrev]; exact HitsGapResiduals.hTol_ofLetters hL hεs.le
  have hz2 : 0 < d.C.zeta2Floor := by rw [eZ2]; exact hW.zeta2Lo_pos
  have haOld : 0 ≤ 1 + d.cG.box.aOldR := by
    rw [eOld]; have := hL.kAmpHold_pos; positivity
  have hp1 : d.cG.box.aPrevR ≤ 1 := by rw [ePrev]; linarith
  have hlo : (1 - 4 * d.L.kGyr * d.epsS / 4) ^ 2 *
      (1 + Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) ≤ 1 := by
    rw [eOld]; exact us0_lo_line_of_linear ha1 hb0 hba
  have hhi : 1 ≤ (1 + 4 * d.L.kGyr * d.epsS / 4) ^ 2 *
      ((1 - d.cG.box.aPrevR) * (1 - (1 - d.cG.box.vthTopLoR) * (Real.pi / 2)) -
        Real.pi / 2 * (d.epsS * (3 + 2 * d.cG.box.aOldR))) := by
    rw [eOld, ePrev, eVth]; exact us0_hi_line_of_linear hb0 hc0 hd0 hs hsa
  have hδ : 0 ≤ 4 * d.L.kGyr * d.epsS := by have := hL.kGyr_pos; positivity
  exact us0_window_of_letters hst hidx hTol hz2 hOld haOld hp1 hδ hlo hhi

/-- Under the same hypotheses, `Us0Facts` holds with tolerance `4 kGyr εs`. -/
theorem us0Facts_ofLetters (d : LeafData) (hst : PreStanding d)
    (hcGeq : d.cG = GrowthBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS)
    (hL : d.L.Valid) (hDom : d.L.Dominates d.W d.P)
    (hεle : d.eps ≤ min (min (1 / 4) d.P.sStar) d.W.Ctl)
    (hidx : Protocol.Readout.stageIndex d.pd (Protocol.Readout.tIn d.pd d.j) = d.j)
    (hOld : OldAmpsAtPlanting d) :
    GrowthAdequate.Us0Facts d.W d.P d.N1 d.k d.j (4 * d.L.kGyr * d.epsS) :=
  ⟨(us0_window_ofLetters d hst hcGeq hL hDom hεle hidx hOld).1,
    (us0_window_ofLetters d hst hcGeq hL hDom hεle hidx hOld).2⟩

end Us0OfLetters
end StageAux
end Skeleton
end AffineCore
