/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.SlopeResidual.InteriorControlChecks
public import DeGregorio.Certificates.SlopeResidual.Global

/-!
# Certified interior slope controls for the smoothed values

The finite integer checks cover all 7999 interior nodes. The global replay identifies
their value numerators with the endpoint-normalized thirty-sweep binary64 computation.
After accounting for the certified candidate error `5/2^55`, the canonical exact-mesh
slopes satisfy `|mᵢ| ≤ -2400 vᵢ`. This is the control inequality at an interior knot for
panels of width `1/800`.

The exact slopes solve the natural-origin/backward-endpoint system on `i/800`.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Profiles.GlobalReplay

open FloatLib.Floats.Formats.BinaryInterchange

/-- The checked candidate has enough margin for its entire certified slope error. -/
private theorem interior_candidate_control (i : Fin 8001) (hi : 0 < i.val ∧ i.val < 8000) :
    |candidateSlopes i| + GlobalReplay.slopeError ≤
      -2400 * Model.toReal (smoothedProfile 30 i) := by
  have hc := all_interior_control_checks i hi
  change |slopeInteger i.val| + residualBudget ≤ -2400 * valueInteger i.val at hc
  have hcr : |(slopeInteger i.val : ℝ)| + residualBudget ≤
      -2400 * (valueInteger i.val : ℝ) := by
    exact_mod_cast hc
  have hD : (0 : ℝ) < denominator := by norm_num [denominator]
  rw [all_values_eq]
  unfold GlobalReplay.slopeError
  change |(slopeInteger i.val : ℝ) / denominator| + residualBudget / denominator ≤
    -2400 * ((valueInteger i.val : ℝ) / denominator)
  rw [abs_div, abs_of_pos hD, ← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hcr hD.le

/-- Every interior canonical slope satisfies the Hermite control inequality. -/
theorem interior_exact_slope_control (i : Fin 8001) (hi : 0 < i.val ∧ i.val < 8000) :
    |exactSlopes i| ≤ -2400 * Model.toReal (smoothedProfile 30 i) := by
  have hc := interior_candidate_control i hi
  have hs := exact_slopes_mem i
  have hlo := neg_abs_le (candidateSlopes i)
  have hhi := le_abs_self (candidateSlopes i)
  apply abs_le.mpr
  constructor <;> linarith [hs.1, hs.2]

end DeGregorio.Profiles.GlobalReplay
