/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.StageAnalysis
public import AffineCore.Design.Proofs.DesignParams.AdmissibleInhabited
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A design and windows that are compatible

We prove `CompatibleInhabited` with the witness design `designW` and the windows `windowsW`. Most
clauses of `StageWindows.Valid` and `DesignParams.Compatible` close by `norm_num`. The window
`G_lo < 1 + I₀` uses only `I₀ ≥ 0` (`I0_nonneg`), and `z_+ ≤ 1/4` uses `sin x ≤ x` so that the
letter `H₂` cancels.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace AffineCore.DesignParams

namespace CompatibleInhabited

/-- The witness windows: `v̄ = 9/4`, `ζ_lo = 3/4`, `ζ_hi = 2`, `G_lo = 1/2`, `G_hi = 4`,
`C_φ = 7 H₂`, `C_Θ = 15 e^4` and the other letters small fractions or integers. -/
def windowsW : StageWindows where
  vbar := 9 / 4
  cv := 3
  cW := 1 / 4
  CW := 5
  CWall := 5
  zetaLo := 3 / 4
  zetaHi := 2
  zeta2Lo := 3 / 8
  cvth := 1 / 2
  Cvth := 2
  Cphi := 7 * DesignParams.AdmissibleInhabited.H2W
  CS := 2
  Glo := 1 / 2
  Ghi := 4
  GallLo := 1 / 2
  GallHi := 4
  cA := 1 / 2
  Ctl := 1
  Cst := 9
  Ch := 1
  COmHat := 13
  CTheta := 15 * Real.exp 4

/-- The integral `I₀` is nonnegative, its integrand being positive on `[0, 1]`. -/
theorem I0_nonneg : 0 ≤ I0 := by
  unfold I0
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro τ hτ
  obtain ⟨h0, _⟩ := hτ
  positivity

/-- The witness windows are valid. -/
theorem windowsW_valid : windowsW.Valid where
  vbar_gt := by norm_num [windowsW]
  cW_pos := by norm_num [windowsW]
  cW_lt := by norm_num [windowsW]
  CW_gt := by norm_num [windowsW]
  zetaLo_pos := by norm_num [windowsW]
  zetaLo_lt_one := by norm_num [windowsW]
  zetaHi_gt := by norm_num [windowsW]
  zeta2Lo_pos := by norm_num [windowsW]
  zeta2Lo_lt_zetaLo := by norm_num [windowsW]
  zeta2Lo_lt := by norm_num [windowsW]
  cvth_pos := by norm_num [windowsW]
  cvth_lt := by norm_num [windowsW]
  Cvth_gt := by norm_num [windowsW]
  CS_gt := by norm_num [windowsW]
  Glo_lt := by
    change (1 / 2 : ℝ) < 1 + I0
    linarith [I0_nonneg]
  Ghi_gt := by norm_num [windowsW]
  GallLo_lt := by norm_num [windowsW]
  GallHi_ge := by norm_num [windowsW]
  cA_pos := by norm_num [windowsW]
  cA_lt_one := by norm_num [windowsW]
  Ctl_pos := by norm_num [windowsW]
  CTheta_gt := by
    change (1 + 13) * Real.exp 4 < 15 * Real.exp 4
    have := Real.exp_pos 4
    nlinarith

/-- The witness design and the witness windows are compatible. -/
theorem designW_compatible : DesignParams.AdmissibleInhabited.designW.Compatible windowsW where
  vbar_lt_cLam := by norm_num [DesignParams.AdmissibleInhabited.designW, windowsW]
  Lambda1_ge := by
    change 2 * 3 * DesignParams.AdmissibleInhabited.H2W ≤ 6 * DesignParams.AdmissibleInhabited.H2W
    linarith
  sStar_le := by
    change 1 / (100 * DesignParams.AdmissibleInhabited.H2W ^ 2) ≤ (1 : ℝ) / 8
    have h := DesignParams.AdmissibleInhabited.two_le_H2W
    rw [div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by norm_num)]
    nlinarith
  zPlus_le := by
    change 3 * (6 * DesignParams.AdmissibleInhabited.H2W) * DesignParams.AdmissibleInhabited.H2W *
        Real.sin (1 / (100 * DesignParams.AdmissibleInhabited.H2W ^ 2)) ≤ 1 / 4
    have h := DesignParams.AdmissibleInhabited.two_le_H2W
    have hx : (0 : ℝ) ≤ 1 / (100 * DesignParams.AdmissibleInhabited.H2W ^ 2) := by positivity
    have hs := Real.sin_le hx
    calc 3 * (6 * DesignParams.AdmissibleInhabited.H2W) * DesignParams.AdmissibleInhabited.H2W *
          Real.sin (1 / (100 * DesignParams.AdmissibleInhabited.H2W ^ 2))
        ≤ 3 * (6 * DesignParams.AdmissibleInhabited.H2W) * DesignParams.AdmissibleInhabited.H2W *
          (1 / (100 * DesignParams.AdmissibleInhabited.H2W ^ 2)) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 18 / 100 := by field_simp; ring
      _ ≤ 1 / 4 := by norm_num
  Cphi_gt := by
    change 3 * DesignParams.AdmissibleInhabited.H2W < 7 * DesignParams.AdmissibleInhabited.H2W
    linarith [DesignParams.AdmissibleInhabited.two_le_H2W]
  CWall_gt := by norm_num [DesignParams.AdmissibleInhabited.designW, windowsW]
  cv_gt := by
    change max (9 / 4 : ℝ) (3 - 1 / 2) < 3
    rw [max_lt_iff]; norm_num
  COmHat_gt := by
    change max (3 : ℝ) (4 * 3) < 13
    rw [max_lt_iff]; norm_num
  Cst_gt := by
    change 4 + 3 + (6 * DesignParams.AdmissibleInhabited.H2W)⁻¹ < (9 : ℝ)
    have h := DesignParams.AdmissibleInhabited.two_le_H2W
    have hinv : (6 * DesignParams.AdmissibleInhabited.H2W)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]; linarith
    linarith
  Ch_gt := by
    change 1 / (100 * DesignParams.AdmissibleInhabited.H2W ^ 2) < (1 : ℝ)
    have h := DesignParams.AdmissibleInhabited.two_le_H2W
    rw [div_lt_one (by positivity)]
    nlinarith

end CompatibleInhabited

/-- Some admissible design and some valid windows are compatible: `designW` and `windowsW`. -/
theorem CompatibleInhabited.proof : CompatibleInhabited :=
  ⟨DesignParams.AdmissibleInhabited.designW, DesignParams.CompatibleInhabited.windowsW,
    DesignParams.AdmissibleInhabited.designW_admissible,
      DesignParams.CompatibleInhabited.windowsW_valid,
    DesignParams.CompatibleInhabited.designW_compatible⟩

end AffineCore.DesignParams
