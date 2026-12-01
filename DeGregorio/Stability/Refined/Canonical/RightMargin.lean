/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.Margins.Cells
public import DeGregorio.Stability.Refined.Canonical.Margins.Checks
public import DeGregorio.Stability.Refined.Canonical.Margins.PanelCover
public import DeGregorio.Stability.Refined.Canonical.Margins.RightCollar

/-!
# The canonical right comparison margin

The final cell is treated after factoring out the support distance, which absorbs
the curvature logarithm. Signed rational enclosures prove the remaining closed
cells, including their spline knots and all fine comparison interpolation nodes.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open Set Profiles _root_.DeGregorio.LinearStability Margins

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes

/-- The canonical right margin required by `EvolvedSpatial.RefinedCertificate`. -/
theorem right_margin (x : ℝ) (hx : x ∈ Ioo (4 : ℝ) 10) :
    0 ≤ Comparison.margin x (f₀ x) (rightProfileFactor 10 f₀ (deriv f₀) x)
      (deriv (deriv u₀) x) (Comparison.coefficient x) := by
  by_cases h : 7999 / 800 ≤ x
  · exact right_margin_collar ⟨h, hx.2⟩
  obtain ⟨i, hi, hi', hp⟩ := exists_right_margin_panel ⟨hx.1, lt_of_not_ge h⟩
  exact (marginCellCheck_sound i (by omega) hi' (margin_cells_checked i) hp).2 hi

end DeGregorio.Stability.Refined.Canonical
