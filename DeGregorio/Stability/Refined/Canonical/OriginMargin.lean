/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.Margins.Cells
public import DeGregorio.Stability.Refined.Canonical.Margins.Checks
public import DeGregorio.Stability.Refined.Canonical.Margins.OriginCollar
public import DeGregorio.Stability.Refined.Canonical.Margins.PanelCover

/-!
# The canonical origin comparison margin

The punctured first cell is treated after dividing out the profile zero. The
remaining cells use signed rational enclosures of the canonical profile factor,
velocity curvature, and comparison coefficient on each complete closed panel.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open Set Profiles _root_.DeGregorio.LinearStability Margins

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes

/-- The canonical origin margin required by `EvolvedSpatial.RefinedCertificate`. -/
theorem origin_margin (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 6) :
    0 ≤ Comparison.margin x (f₀ x) (originProfileFactor f₀ (deriv f₀) x)
      (deriv (deriv u₀) x) (Comparison.coefficient x) := by
  by_cases h : x ≤ 1 / 800
  · exact origin_margin_collar ⟨hx.1, h⟩
  obtain ⟨i, hi, hi', hp⟩ := exists_origin_margin_panel ⟨lt_of_not_ge h, hx.2⟩
  exact (marginCellCheck_sound i hi (by omega) (margin_cells_checked i) hp).1 hi'

end DeGregorio.Stability.Refined.Canonical
