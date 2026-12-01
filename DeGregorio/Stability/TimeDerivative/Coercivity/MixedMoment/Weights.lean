/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Profiles.EnergyWeights.Definitions
public import DeGregorio.Stability.TimeDerivative.Coercivity.Velocity

/-!
# Rational multiplier conditions for the mixed moment envelope

The origin condition is the checked polynomial in `Profiles.EnergyWeights`.
The endpoint condition below uses exact rational Bernstein coefficients on two
closed intervals. Transferring either condition to the canonical vorticity
weight still requires the corresponding lower comparison for that weight.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment

open Profiles

/-- The reflected endpoint comparison with coefficient `17/2000`. -/
def endpointPhi (x : ℝ) : ℝ :=
  (17 / 2000) / (x - 10) ^ 2 + (17 / 2000) / (x + 10) ^ 2

/-- The right multiplier used with `αL = 500`. -/
def endpointXi (x : ℝ) : ℝ :=
  1 / (10 - x) + (11 / 500) * (10 - x)

/-- The reciprocal square root of the combined left and right multipliers. -/
def envelope (x : ℝ) : ℝ :=
  √(1 / (interiorXi x / (28 / 5) + endpointXi x / 500))

/-- The mixed pointwise envelope is measurable on the whole real line. -/
theorem measurable_envelope : Measurable envelope := by
  unfold envelope interiorXi endpointXi
  fun_prop

/-- Both endpoint multipliers are strictly positive inside the support. -/
theorem multiplier_sum_pos {x : ℝ} (hx : x ∈ Ioo 0 10) :
    0 < interiorXi x / (28 / 5) + endpointXi x / 500 := by
  unfold interiorXi endpointXi
  have hx0 := hx.1
  have hxL : 0 < 10 - x := sub_pos.mpr hx.2
  positivity

/-- Differentiation of the rational endpoint multiplier away from ten. -/
theorem hasDerivAt_endpointXi {x : ℝ} (hx : x < 10) :
    HasDerivAt endpointXi (1 / (10 - x) ^ 2 - 11 / 500) x := by
  unfold endpointXi
  cas using (sub_pos.mpr hx).ne'

/-- The numerator of the endpoint Riccati condition after clearing all poles. -/
def endpointPolynomial (x : ℝ) : ℝ :=
  -121 * x ^ 8 / 250000 + 121 * x ^ 7 / 12500 + 1133 * x ^ 6 / 500000 -
    242 * x ^ 5 / 125 + 137749 * x ^ 4 / 10000 + 3937 * x ^ 3 / 50 -
    20459 * x ^ 2 / 25 + 194 * x + 7081

/-- Exact Bernstein positivity on the first half of the interval. -/
private theorem endpointPolynomial_nonneg_left {x : ℝ} (hx : x ∈ Icc 0 5) :
    0 ≤ endpointPolynomial x := by
  let z := x / 5
  have hz : 0 ≤ z := by dsimp [z]; linarith [hx.1]
  have hzc : 0 ≤ 1 - z := by dsimp [z]; linarith [hx.2]
  have he : endpointPolynomial x =
      7081 * (1 - z) ^ 8 +
      57618 * z * (1 - z) ^ 7 +
      184599 * z ^ 2 * (1 - z) ^ 6 +
      (607989 / 2) * z ^ 3 * (1 - z) ^ 5 +
      (4488909 / 16) * z ^ 4 * (1 - z) ^ 4 +
      (592473 / 4) * z ^ 5 * (1 - z) ^ 3 +
      (1399017 / 32) * z ^ 6 * (1 - z) ^ 2 +
      (112173 / 16) * z ^ 7 * (1 - z) +
      (19085 / 32) * z ^ 8 := by
    dsimp [z, endpointPolynomial]
    cas
  rw [he]
  positivity

/-- Exact Bernstein positivity on the second half, including the endpoint. -/
private theorem endpointPolynomial_nonneg_right {x : ℝ} (hx : x ∈ Icc 5 10) :
    0 ≤ endpointPolynomial x := by
  let z := (x - 5) / 5
  have hz : 0 ≤ z := by dsimp [z]; linarith [hx.1]
  have hzc : 0 ≤ 1 - z := by dsimp [z]; linarith [hx.2]
  have he : endpointPolynomial x =
      (19085 / 32) * (1 - z) ^ 8 +
      (40507 / 16) * z * (1 - z) ^ 7 +
      (395693 / 32) * z ^ 2 * (1 - z) ^ 6 +
      (438359 / 8) * z ^ 3 * (1 - z) ^ 5 +
      (2039659 / 16) * z ^ 4 * (1 - z) ^ 4 +
      153520 * z ^ 5 * (1 - z) ^ 3 +
      94657 * z ^ 6 * (1 - z) ^ 2 +
      25180 * z ^ 7 * (1 - z) +
      740 * z ^ 8 := by
    dsimp [z, endpointPolynomial]
    cas
  rw [he]
  positivity

/-- The endpoint multiplier condition holds everywhere between the poles. -/
theorem endpoint_weight_condition {x : ℝ} (hx : x ∈ Ioo 0 10) :
    endpointXi x ^ 2 ≤
      500 * (comparisonPsi x / 50) * (500 * endpointPhi x + deriv endpointXi x) := by
  rw [(hasDerivAt_endpointXi hx.2).deriv]
  have hx0 := hx.1
  have hxL : 0 < 10 - x := sub_pos.mpr hx.2
  have hxR : 0 < x + 10 := by linarith [hx.1]
  have hden : 0 < x ^ 2 * (10 - x) ^ 2 * (x + 10) ^ 2 := by positivity
  have he :
      (500 * (comparisonPsi x / 50) *
          (500 * endpointPhi x + (1 / (10 - x) ^ 2 - 11 / 500)) -
        endpointXi x ^ 2) * (x ^ 2 * (10 - x) ^ 2 * (x + 10) ^ 2) =
        endpointPolynomial x := by
    unfold comparisonPsi endpointPhi endpointXi endpointPolynomial
    have hne : x ≠ 0 ∧ 10 - x ≠ 0 ∧ x + 10 ≠ 0 ∧ x - 10 ≠ 0 :=
      ⟨hx.1.ne', hxL.ne', hxR.ne', sub_ne_zero.mpr hx.2.ne⟩
    cas using hne
  apply sub_nonneg.mp
  apply (mul_nonneg_iff_of_pos_right hden).mp
  rw [he]
  by_cases h : x ≤ 5
  · exact endpointPolynomial_nonneg_left ⟨hx.1.le, h⟩
  · exact endpointPolynomial_nonneg_right ⟨(lt_of_not_ge h).le, hx.2.le⟩

/-- The certified derivative comparison, including the energy mixing factor. -/
private theorem comparisonPsi_div_le_derivativeWeight {x : ℝ} (hx : x ∈ Ioo 0 10) :
    comparisonPsi x / 50 ≤ derivativeWeight x := by
  have h := div_le_div_of_nonneg_right
    (comparisonPsi_le_derivativeEnergyWeight_exactSlopes hx) (by norm_num : (0 : ℝ) ≤ 50)
  simpa only [derivativeWeight_eq, div_eq_mul_inv, one_mul, mul_comm] using h

/-- Transfer the already checked origin condition through the two weight floors. -/
theorem interior_condition {x : ℝ} (hx : x ∈ Ioo 0 10)
    (hφ : comparisonPhi x ≤ weight x) :
    interiorXi x ^ 2 ≤
      (28 / 5) * derivativeWeight x * ((28 / 5) * weight x - deriv interiorXi x) := by
  have hx0 := hx.1
  have hξ : 0 ≤ (28 / 5) * comparisonPhi x - deriv interiorXi x := by
    rw [(hasDerivAt_interiorXi x hx.1).deriv]
    unfold comparisonPhi
    have hpos : 0 < 3 / x ^ 4 + 1 / (80 * x ^ 2) := by positivity
    have hφpos : 0 < (23 / 20 : ℝ) * (1 / x ^ 4 + 1 / (50 * x ^ 2)) := by positivity
    linarith
  have h := interior_weight_condition x hx.1 hx.2
  have he :
      (1 / 50) * ((28 / 5) * comparisonPhi x - deriv interiorXi x) *
          (28 / 5) * comparisonPsi x =
        ((28 / 5) * (comparisonPsi x / 50)) *
          ((28 / 5) * comparisonPhi x - deriv interiorXi x) := by ring
  rw [he] at h
  exact h.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (comparisonPsi_div_le_derivativeWeight hx) (by norm_num))
    (by linarith) hξ (mul_nonneg (by norm_num) (derivativeWeight_pos hx).le))

/-- Transfer the endpoint condition through the certified derivative floor and
an endpoint vorticity-weight comparison. -/
theorem endpoint_condition {x : ℝ} (hx : x ∈ Ioo 0 10)
    (hφ : endpointPhi x ≤ weight x) :
    endpointXi x ^ 2 ≤
      500 * derivativeWeight x * (500 * weight x + deriv endpointXi x) := by
  have hψ : 0 < comparisonPsi x / 50 := by unfold comparisonPsi; positivity
  have h := endpoint_weight_condition hx
  have hξ : 0 ≤ 500 * endpointPhi x + deriv endpointXi x :=
    (mul_nonneg_iff_of_pos_left (mul_pos (by norm_num) hψ)).mp ((sq_nonneg _).trans h)
  exact h.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (comparisonPsi_div_le_derivativeWeight hx) (by norm_num))
    (by linarith) hξ (mul_nonneg (by norm_num) (derivativeWeight_pos hx).le))

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment
