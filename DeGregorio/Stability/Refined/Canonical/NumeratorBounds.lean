/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.BoundaryControls
public import DeGregorio.Stability.Refined.Canonical.NumeratorAlgebra

/-!
# Reciprocal-weight bounds for the derivative boundary numerators

Near the endpoints the exact spline factorizations cancel the apparent poles
of the outgoing derivative. Away from them, the positive terms in the refined
bulk density control the two derivative numerators. The constants below are
used only for the `L²` domains, not for the signed Gram estimate.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Stability.Refined.Canonical

open Profiles Set
open _root_.DeGregorio.LinearStability

local notation "f₀" => interpolatedProfile exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f₀
local notation "φ" =>
  energyWeight 10 (1 / 200) (1 / 250) originCutoff rightCutoff f₀ (deriv f₀)
local notation "A₀" => (fun x : ℝ ↦ deriv (deriv f₀) x * ψ x)
local notation "AX" => refinedCoefficientRightDeriv
local notation "W₀" => Refined.boundaryWeight 10 A₀ AX φ

/-- The left derivative numerator has a bounded square divided by the reserve. -/
theorem r2_sq_le_boundaryWeight {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) :
    Refined.r2 AX x ^ 2 ≤ 10 ^ 24 * W₀ x := by
  have hW := (boundaryWeight_pos hx).le
  by_cases hs : x ≤ 13 / 2
  · simp only [Refined.r2, Refined.stepLeft, ite_eq_left hs, mul_one]
    by_cases ho : x < 1 / 800
    · exact (left_numerator_sq_le_of_origin hx
        (abs_scaledCoefficients_origin ⟨hx.1, ho⟩).2
        (boundaryWeight_origin_floor hx)).trans (by nlinarith)
    · apply left_numerator_sq_le_of_bulk ⟨le_of_not_gt ho, hx.2.le⟩ hW
      simpa only [Refined.stepLeft, ite_eq_left hs, mul_one] using
        leftDensity_le_boundaryWeight hx
  · simp only [Refined.r2, Refined.stepLeft, ite_eq_right hs, mul_zero,
      zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    positivity

/-- The right derivative numerator also has a bounded reciprocal-weight square. -/
theorem r3_sq_le_boundaryWeight {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) :
    Refined.r3 10 AX x ^ 2 ≤ 1000000 * W₀ x := by
  have hW := (boundaryWeight_pos hx).le
  by_cases hs : x ≤ 13 / 2
  · simp only [Refined.r3, Refined.stepRight, Refined.stepLeft, ite_eq_left hs,
      sub_self, mul_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    positivity
  · simp only [Refined.r3, Refined.stepRight, Refined.stepLeft, ite_eq_right hs,
      sub_zero, mul_one]
    by_cases he : 3999 / 400 ≤ x
    · exact right_numerator_sq_le_of_endpoint he
        (abs_scaledCoefficients_right ⟨he, hx.2⟩).2 (boundaryWeight_constant_floor hx)
    · apply right_numerator_sq_le_of_bulk (le_of_not_ge he) hW
      simpa only [Refined.stepRight, Refined.stepLeft, ite_eq_right hs, sub_zero, mul_one] using
        rightDensity_le_boundaryWeight hx

end DeGregorio.Stability.Refined.Canonical
