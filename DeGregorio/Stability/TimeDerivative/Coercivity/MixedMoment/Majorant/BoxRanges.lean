/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant.Boxes
public meta import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant.Boxes

/-!
# Coefficient checks on the middle adaptive boxes

CEGA checks the boxes `90` to `179`, in ranges of 15 boxes.
-/

@[expose] public section

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant

open CAS.Numerics

private theorem box_coefficients_checked_90 :
    natAll 15 (fun k ↦ boxCoefficientBoolCheck (90 + k)) = true := by
  cega [fast]

private theorem box_coefficients_checked_105 :
    natAll 15 (fun k ↦ boxCoefficientBoolCheck (105 + k)) = true := by
  cega [fast]

private theorem box_coefficients_checked_120 :
    natAll 15 (fun k ↦ boxCoefficientBoolCheck (120 + k)) = true := by
  cega [fast]

private theorem box_coefficients_checked_135 :
    natAll 15 (fun k ↦ boxCoefficientBoolCheck (135 + k)) = true := by
  cega [fast]

private theorem box_coefficients_checked_150 :
    natAll 15 (fun k ↦ boxCoefficientBoolCheck (150 + k)) = true := by
  cega [fast]

private theorem box_coefficients_checked_165 :
    natAll 15 (fun k ↦ boxCoefficientBoolCheck (165 + k)) = true := by
  cega [fast]

/-- The first 180 boxes pass their coefficient check. -/
theorem boxCoefficientBoolCheck_of_lt_180 {j : ℕ} (hhi : j < 180) :
    boxCoefficientBoolCheck j = true := by
  rcases (by omega : j < 90 ∨ (90 ≤ j ∧ j < 105) ∨ (105 ≤ j ∧ j < 120) ∨ (120 ≤ j ∧ j < 135) ∨
      (135 ≤ j ∧ j < 150) ∨ (150 ≤ j ∧ j < 165) ∨ 165 ≤ j) with h | h | h | h | h | h | h
  · exact boxCoefficientBoolCheck_of_lt_90 h
  · exact natAll_range_spec box_coefficients_checked_90 h.1 (by omega)
  · exact natAll_range_spec box_coefficients_checked_105 h.1 (by omega)
  · exact natAll_range_spec box_coefficients_checked_120 h.1 (by omega)
  · exact natAll_range_spec box_coefficients_checked_135 h.1 (by omega)
  · exact natAll_range_spec box_coefficients_checked_150 h.1 (by omega)
  · exact natAll_range_spec box_coefficients_checked_165 h (by omega)

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant
