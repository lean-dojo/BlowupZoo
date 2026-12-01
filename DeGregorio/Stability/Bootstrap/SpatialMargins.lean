/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Profiles.NonlinearWeightBounds.Transition
public import DeGregorio.Profiles.Perturbations.Velocity
public import DeGregorio.Stability.Bootstrap.SpatialCross
public import DeGregorio.LinearStability.Estimates.SpatialNonlinear
public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Certificate

/-!
# Certified spatial nonlinear margins

The exact velocity envelopes and Taylor remainder factors give `Z₁ ≤ 100` and
`Z₂ + Z₃ ≤ 100` once the two logarithmic moments have their certified bounds.
Four regions suffice: the origin, the cutoff transition, and two right regions
where signed logarithmic estimates preserve the endpoint cancellation.

These are pointwise bounds for the canonical weights. The integral nonlinear
estimate built on them is in `SpatialNonlinear`. Chen, Hou and Huang use `Z₁` and `Z₂ + Z₃` in
the second and third inequalities of (11.3) of their supplementary material; we bound them by
the constant `100`, the cubic coefficient of the energy barrier in `Certificates.ScalarClosure`.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 10.2, equations (10.15), (10.18) and (10.20), and
  Section 11, equation (11.3).
-/

@[expose] public section

noncomputable section

open Set

namespace DeGregorio.Stability.EvolvedSpatial

open Profiles Profiles.NonlinearWeightBounds TimeDerivative.Coercivity
open TimeDerivative.Coercivity.MixedMoment
open _root_.DeGregorio.LinearStability

local notation "f" => interpolatedProfile exactSlopes
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250) originCutoff rightCutoff f (deriv f)
local notation "ψ" => derivativeEnergyWeight 10 f
local notation "A₀" => (fun x : ℝ ↦ √((28 / 5) / interiorXi x))
local notation "AL" => (fun x : ℝ ↦ √(500 / endpointXi x))
local notation "R₀" => (fun x : ℝ ↦ 2 / 5 * √(28 / 5 : ℝ) * x ^ (3 / 2 : ℝ))
local notation "RL" => (fun x : ℝ ↦ 2 / 3 * √(500 : ℝ) * (10 - x) ^ (1 / 2 : ℝ))

private theorem origin_power_sq {x : ℝ} (hx : 0 ≤ x) :
    (√(28 / 5 : ℝ) * x ^ (3 / 2 : ℝ)) ^ 2 = (28 / 5 : ℝ) * x ^ 3 := by
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 28 / 5),
    ← Real.rpow_natCast (x ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hx]
  norm_num

private theorem origin_envelopes_left {x : ℝ} (hx : x ∈ Ioc 0 5) :
    √((28 / 5) / interiorXi x) ≤ 27 ∧
      2 / 5 * √(28 / 5 : ℝ) * x ^ (3 / 2 : ℝ) ≤ 11 := by
  have hp := origin_power_sq hx.1.le
  have hx3 : x ^ 3 ≤ (5 : ℝ) ^ 3 := pow_le_pow_left₀ hx.1.le hx.2 3
  have hs : √(28 / 5 : ℝ) * x ^ (3 / 2 : ℝ) ≤ 27 := by nlinarith
  refine ⟨(sqrt_div_interiorXi_le hx.1).trans hs, ?_⟩
  have he : (2 / 5 * √(28 / 5 : ℝ) * x ^ (3 / 2 : ℝ)) ^ 2 =
      4 / 25 * (√(28 / 5 : ℝ) * x ^ (3 / 2 : ℝ)) ^ 2 := by ring
  nlinarith

private theorem origin_envelopes_middle {x : ℝ} (hx : x ∈ Ioc 0 6) :
    √((28 / 5) / interiorXi x) ≤ 289 / 10 ∧
      2 / 5 * √(28 / 5 : ℝ) * x ^ (3 / 2 : ℝ) ≤ 348 / 25 := by
  have hxpos := hx.1
  have hx0 := hx.1.ne'
  have hd : 0 < 80 + x ^ 2 := by positivity
  have he : (28 / 5) / interiorXi x = 448 * x ^ 3 / (80 + x ^ 2) := by
    unfold interiorXi
    cas
  have hc : 0 ≤ (6 - x) * (116 * x ^ 2 + 480 * x + 2880) := by
    exact mul_nonneg (sub_nonneg.mpr hx.2) (by positivity)
  have hf : (6 - x) * (116 * x ^ 2 + 480 * x + 2880) =
      216 * (80 + x ^ 2) - 116 * x ^ 3 := by cas
  have hratio : 448 * x ^ 3 / (80 + x ^ 2) ≤ (24192 / 29 : ℝ) := by
    apply (div_le_iff₀ hd).mpr
    nlinarith only [hc, hf]
  refine ⟨?_, ?_⟩
  · rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 289 / 10), he]
    exact hratio.trans (by norm_num)
  · have hp := origin_power_sq hx.1.le
    have hx3 : x ^ 3 ≤ (6 : ℝ) ^ 3 := pow_le_pow_left₀ hx.1.le hx.2 3
    have he' : (2 / 5 * √(28 / 5 : ℝ) * x ^ (3 / 2 : ℝ)) ^ 2 =
        4 / 25 * (√(28 / 5 : ℝ) * x ^ (3 / 2 : ℝ)) ^ 2 := by ring
    nlinarith

private theorem endpoint_envelope_sq {x : ℝ} (hx : x < 10) :
    500 / endpointXi x = 500 * (10 - x) / (1 + 11 / 500 * (10 - x) ^ 2) := by
  have hr := sub_pos.mpr hx
  unfold endpointXi
  cas

private theorem endpoint_power_sq {x : ℝ} (hx : x ≤ 10) :
    (√(500 : ℝ) * (10 - x) ^ (1 / 2 : ℝ)) ^ 2 = 500 * (10 - x) := by
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 500),
    ← Real.rpow_natCast ((10 - x) ^ (1 / 2 : ℝ)) 2,
    ← Real.rpow_mul (sub_nonneg.mpr hx)]
  norm_num

private theorem endpoint_envelopes_middle {x : ℝ} (hx : x ∈ Ico 6 10) :
    √(500 / endpointXi x) ≤ 40 ∧
      2 / 3 * √(500 : ℝ) * (10 - x) ^ (1 / 2 : ℝ) ≤ 30 := by
  have hr : 0 ≤ 10 - x := (sub_pos.mpr hx.2).le
  have hr4 : 10 - x ≤ 4 := by linarith [hx.1]
  refine ⟨?_, ?_⟩
  · rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 40), endpoint_envelope_sq hx.2]
    apply (div_le_iff₀ (by positivity : 0 < 1 + 11 / 500 * (10 - x) ^ 2)).mpr
    nlinarith [sq_nonneg ((10 - x) - 4)]
  · have hp := endpoint_power_sq hx.2.le
    have he : (2 / 3 * √(500 : ℝ) * (10 - x) ^ (1 / 2 : ℝ)) ^ 2 =
        4 / 9 * (√(500 : ℝ) * (10 - x) ^ (1 / 2 : ℝ)) ^ 2 := by ring
    nlinarith

private theorem endpoint_envelopes_right {x : ℝ} (hx : x ∈ Ico 7 10) :
    √(500 / endpointXi x) ≤ 36 ∧
      2 / 3 * √(500 : ℝ) * (10 - x) ^ (1 / 2 : ℝ) ≤ 26 := by
  have hr : 0 ≤ 10 - x := (sub_pos.mpr hx.2).le
  have hr3 : 10 - x ≤ 3 := by linarith [hx.1]
  refine ⟨?_, ?_⟩
  · rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 36), endpoint_envelope_sq hx.2]
    apply (div_le_iff₀ (by positivity : 0 < 1 + 11 / 500 * (10 - x) ^ 2)).mpr
    nlinarith [sq_nonneg ((10 - x) - 3)]
  · have hp := endpoint_power_sq hx.2.le
    have he : (2 / 3 * √(500 : ℝ) * (10 - x) ^ (1 / 2 : ℝ)) ^ 2 =
        4 / 9 * (√(500 : ℝ) * (10 - x) ^ (1 / 2 : ℝ)) ^ 2 := by ring
    nlinarith

private theorem endpoint_envelopes_half {x : ℝ} (hx : x ∈ Ico 5 10) :
    √(500 / endpointXi x) ≤ 50 ∧
      2 / 3 * √(500 : ℝ) * (10 - x) ^ (1 / 2 : ℝ) ≤ 100 / 3 := by
  have hp := endpoint_power_sq hx.2.le
  have h : √(500 : ℝ) * (10 - x) ^ (1 / 2 : ℝ) ≤ 50 := by nlinarith [hx.1]
  refine ⟨(sqrt_div_endpointXi_le hx.2).trans h, ?_⟩
  nlinarith only [h]

private theorem origin_vorticity_ratio_left {x : ℝ} (hx : x ∈ Ioc 0 5) :
    |x * deriv φ x / (2 * φ x)| ≤ 2 := by
  have h := abs_scaled_logDeriv_energyWeight_exactSlopes_le_four
    (show x ∈ Ioo 0 10 from ⟨hx.1, by linarith [hx.2]⟩)
  rw [min_eq_left (by linarith [hx.2])] at h
  have he : x * deriv φ x / (2 * φ x) = (x * deriv φ x / φ x) / 2 := by ring
  rw [he, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [h]

private theorem origin_vorticity_ratio_middle {x : ℝ} (hx : x ∈ Icc 5 6) :
    |x * deriv φ x / (2 * φ x)| ≤ 3 := by
  have hx10 : x ∈ Ioo 0 10 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hφ := energyWeight_pos hx10
  have h := logBound_energyWeight_exactSlopes_four hx10
  rw [min_eq_right (by linarith [hx.1])] at h
  have hxratio : x ≤ (3 / 2 : ℝ) * (10 - x) := by linarith [hx.2]
  have hmul := mul_le_mul_of_nonneg_right hxratio (abs_nonneg (deriv φ x))
  rw [abs_div, abs_mul, abs_of_pos hx10.1, abs_of_pos (by positivity : 0 < 2 * φ x)]
  apply (div_le_iff₀ (by positivity : 0 < 2 * φ x)).mpr
  nlinarith only [h, hmul]

private theorem origin_derivative_ratio {x : ℝ} (hx : x ∈ Ioc 0 5) :
    |x * deriv ψ x / (2 * ψ x)| ≤ 3 / 2 := by
  have hx10 : x ∈ Ioo 0 10 := ⟨hx.1, by linarith [hx.2]⟩
  have hψ := derivativeEnergyWeight_pos hx10 (interpolatedProfile_exactSlopes_neg hx10)
  have h := logBound_derivativeEnergyWeight_exactSlopes_three hx10
  rw [min_eq_left (by linarith [hx.2])] at h
  rw [abs_div, abs_mul, abs_of_pos hx.1, abs_of_pos (by positivity : 0 < 2 * ψ x)]
  apply (div_le_iff₀ (by positivity : 0 < 2 * ψ x)).mpr
  nlinarith only [h]

private theorem endpoint_vorticity_ratios_middle {x : ℝ} (hx : x ∈ Icc 6 7) :
    |(3 / 2 : ℝ) + (x - 10) * deriv φ x / (2 * φ x)| ≤ 9 / 4 ∧
      |(x - 10) * deriv φ x / (2 * φ x)| ≤ 3 / 4 := by
  have hx10 : x ∈ Ico 6 10 := ⟨hx.1, by linarith [hx.2]⟩
  have h₀ := (logDeriv_energyWeight_right_bounds hx10).1
  have h₁ := logDeriv_energyWeight_right_le_six_fifths hx10 hx.2
  have he : (x - 10) * deriv φ x / (2 * φ x) =
      -((10 - x) * deriv φ x / φ x) / 2 := by ring
  rw [he]
  constructor <;> rw [abs_le] <;> constructor <;> linarith only [h₀, h₁]

private theorem endpoint_vorticity_ratios_right {x : ℝ} (hx : x ∈ Ico 7 10) :
    |(3 / 2 : ℝ) + (x - 10) * deriv φ x / (2 * φ x)| ≤ 9 / 4 ∧
      |(x - 10) * deriv φ x / (2 * φ x)| ≤ 11 / 10 := by
  have h := logDeriv_energyWeight_right_bounds ⟨by linarith [hx.1], hx.2⟩
  have he : (x - 10) * deriv φ x / (2 * φ x) =
      -((10 - x) * deriv φ x / φ x) / 2 := by ring
  rw [he]
  constructor <;> rw [abs_le] <;> constructor <;> linarith only [h.1, h.2]

private theorem endpoint_derivative_ratio {x : ℝ} (hx : x ∈ Ico 5 10) :
    |(x - 10) * deriv ψ x / (2 * ψ x)| ≤ 5 / 6 := by
  have h := abs_logDeriv_derivativeEnergyWeight_right_le_five_thirds hx
  have he : (x - 10) * deriv ψ x / (2 * ψ x) =
      -((10 - x) * deriv ψ x / ψ x) / 2 := by ring
  rw [he, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [h]

private theorem vorticity_coefficient_left {γ x : ℝ}
    (hγ : γ ≤ (canonicalMomentParameters.M0 : ℝ))
    (hx : x ∈ Ioc 0 5) :
    endpointNonlinearCoefficient (3 / 2) γ (A₀ x) (R₀ x) x (φ x) (deriv φ x) ≤ 100 := by
  have h := origin_vorticity_ratio_left hx
  have he := origin_envelopes_left hx
  have ht : |(3 / 2 : ℝ) + x * deriv φ x / (2 * φ x)| ≤ 7 / 2 := by
    have := abs_add_le (3 / 2 : ℝ) (x * deriv φ x / (2 * φ x))
    norm_num at this
    linarith only [h, this]
  exact (endpointNonlinearCoefficient_le_of_bounds
    (by norm_num [canonicalMomentParameters]) (by norm_num [canonicalMomentParameters])
    (by norm_num [canonicalMomentParameters]) hγ he.1 he.2 ht h).trans
      (by norm_num [canonicalMomentParameters])

private theorem vorticity_coefficient_middle {γ x : ℝ}
    (hγ : γ ≤ (canonicalMomentParameters.M0 : ℝ))
    (hx : x ∈ Icc 5 6) :
    endpointNonlinearCoefficient (3 / 2) γ (A₀ x) (R₀ x) x (φ x) (deriv φ x) ≤ 100 := by
  have h := origin_vorticity_ratio_middle hx
  have he := origin_envelopes_middle ⟨by linarith [hx.1], hx.2⟩
  have ht : |(3 / 2 : ℝ) + x * deriv φ x / (2 * φ x)| ≤ 9 / 2 := by
    have := abs_add_le (3 / 2 : ℝ) (x * deriv φ x / (2 * φ x))
    norm_num at this
    linarith only [h, this]
  exact (endpointNonlinearCoefficient_le_of_bounds
    (by norm_num [canonicalMomentParameters]) (by norm_num [canonicalMomentParameters])
    (by norm_num [canonicalMomentParameters]) hγ he.1 he.2 ht h).trans
      (by norm_num [canonicalMomentParameters])

private theorem vorticity_coefficient_right_middle {γ x : ℝ}
    (hγ : γ ≤ (canonicalMomentParameters.ML : ℝ))
    (hx : x ∈ Icc 6 7) :
    endpointNonlinearCoefficient (3 / 2) γ (AL x) (RL x) (x - 10)
      (φ x) (deriv φ x) ≤ 100 := by
  have h := endpoint_vorticity_ratios_middle hx
  have he := endpoint_envelopes_middle ⟨hx.1, by linarith [hx.2]⟩
  exact (endpointNonlinearCoefficient_le_of_bounds
    (by norm_num [canonicalMomentParameters]) (by norm_num [canonicalMomentParameters])
    (by norm_num [canonicalMomentParameters]) hγ he.1 he.2 h.1 h.2).trans
      (by norm_num [canonicalMomentParameters])

private theorem vorticity_coefficient_right {γ x : ℝ}
    (hγ : γ ≤ (canonicalMomentParameters.ML : ℝ))
    (hx : x ∈ Ico 7 10) :
    endpointNonlinearCoefficient (3 / 2) γ (AL x) (RL x) (x - 10)
      (φ x) (deriv φ x) ≤ 100 := by
  have h := endpoint_vorticity_ratios_right hx
  have he := endpoint_envelopes_right hx
  exact (endpointNonlinearCoefficient_le_of_bounds
    (by norm_num [canonicalMomentParameters]) (by norm_num [canonicalMomentParameters])
    (by norm_num [canonicalMomentParameters]) hγ he.1 he.2 h.1 h.2).trans
      (by norm_num [canonicalMomentParameters])

private theorem derivative_coefficient_left {γ x : ℝ}
    (hγ : γ ≤ (canonicalMomentParameters.M0 : ℝ))
    (hx : x ∈ Ioc 0 5) :
    endpointNonlinearCoefficient (1 / 2) γ (A₀ x) (R₀ x) x (ψ x) (deriv ψ x) ≤ 63 := by
  have h := origin_derivative_ratio hx
  have he := origin_envelopes_left hx
  have ht : |(1 / 2 : ℝ) + x * deriv ψ x / (2 * ψ x)| ≤ 2 := by
    have := abs_add_le (1 / 2 : ℝ) (x * deriv ψ x / (2 * ψ x))
    norm_num at this
    linarith only [h, this]
  exact (endpointNonlinearCoefficient_le_of_bounds
    (by norm_num [canonicalMomentParameters]) (by norm_num [canonicalMomentParameters])
    (by norm_num [canonicalMomentParameters]) hγ he.1 he.2 ht h).trans
      (by norm_num [canonicalMomentParameters])

private theorem derivative_coefficient_right {γ x : ℝ}
    (hγ : γ ≤ (canonicalMomentParameters.ML : ℝ))
    (hx : x ∈ Ico 5 10) :
    endpointNonlinearCoefficient (1 / 2) γ (AL x) (RL x) (x - 10)
      (ψ x) (deriv ψ x) ≤ 63 := by
  have h := endpoint_derivative_ratio hx
  have he := endpoint_envelopes_half hx
  have ht : |(1 / 2 : ℝ) + (x - 10) * deriv ψ x / (2 * ψ x)| ≤ 4 / 3 := by
    have := abs_add_le (1 / 2 : ℝ) ((x - 10) * deriv ψ x / (2 * ψ x))
    norm_num at this
    linarith only [h, this]
  exact (endpointNonlinearCoefficient_le_of_bounds
    (by norm_num [canonicalMomentParameters]) (by norm_num [canonicalMomentParameters])
    (by norm_num [canonicalMomentParameters]) hγ he.1 he.2 ht h).trans
      (by norm_num [canonicalMomentParameters])

/-- The canonical vorticity coefficient is at most `100` throughout the support.
Only the two endpoint trace constants need to be bounded. -/
private theorem spatialNonlinearCoefficient_vorticity_le {γ₀ γL x : ℝ}
    (hγ₀ : γ₀ ≤ (canonicalMomentParameters.M0 : ℝ))
    (hγL : γL ≤ (canonicalMomentParameters.ML : ℝ)) (hx : x ∈ Ioo 0 10) :
    spatialNonlinearCoefficient (3 / 2) γ₀ γL (A₀ x) (AL x) (R₀ x) (RL x)
      10 x (φ x) (deriv φ x) ≤ 100 := by
  by_cases hx5 : x ≤ 5
  · exact (min_le_left _ _).trans (vorticity_coefficient_left hγ₀ ⟨hx.1, hx5⟩)
  by_cases hx6 : x ≤ 6
  · exact (min_le_left _ _).trans
      (vorticity_coefficient_middle hγ₀ ⟨by linarith, hx6⟩)
  by_cases hx7 : x ≤ 7
  · exact (min_le_right _ _).trans
      (vorticity_coefficient_right_middle hγL ⟨by linarith, hx7⟩)
  exact (min_le_right _ _).trans (vorticity_coefficient_right hγL ⟨by linarith, hx.2⟩)

/-- The derivative transport coefficient leaves `37` for the curvature term. -/
private theorem spatialNonlinearCoefficient_derivative_le {γ₀ γL x : ℝ}
    (hγ₀ : γ₀ ≤ (canonicalMomentParameters.M0 : ℝ))
    (hγL : γL ≤ (canonicalMomentParameters.ML : ℝ)) (hx : x ∈ Ioo 0 10) :
    spatialNonlinearCoefficient (1 / 2) γ₀ γL (A₀ x) (AL x) (R₀ x) (RL x)
      10 x (ψ x) (deriv ψ x) ≤ 63 := by
  by_cases hx5 : x ≤ 5
  · exact (min_le_left _ _).trans (derivative_coefficient_left hγ₀ ⟨hx.1, hx5⟩)
  exact (min_le_right _ _).trans (derivative_coefficient_right hγL ⟨by linarith, hx.2⟩)

/-- The derivative transport and curvature coefficients share budget `100`. -/
private theorem spatialNonlinearCoefficient_derivative_add_cross_le {γ₀ γL x : ℝ}
    (hγ₀ : γ₀ ≤ (canonicalMomentParameters.M0 : ℝ))
    (hγL : γL ≤ (canonicalMomentParameters.ML : ℝ)) (hx : x ∈ Ioo 0 10) :
    spatialNonlinearCoefficient (1 / 2) γ₀ γL (A₀ x) (AL x) (R₀ x) (RL x)
        10 x (ψ x) (deriv ψ x) +
      spatialCrossCoefficient 18 (envelope x) (ψ x) (comparisonPsi x) ≤ 100 := by
  have h₂ := spatialNonlinearCoefficient_derivative_le hγ₀ hγL hx
  have h₃ := spatialCrossCoefficient_canonical_envelope_le hx
  linarith only [h₂, h₃]

/-- Given the two moment-integral bounds `MomentIntegralBounds` (proved as
`MixedMoment.Moments.moment_integral_bounds`), both spatial nonlinear coefficients are at
most `100`. -/
theorem spatial_nonlinear_margins_of_momentIntegralBounds (hQ : MomentIntegralBounds)
    {x : ℝ} (hx : x ∈ Ioo 0 10) :
    spatialNonlinearCoefficient (3 / 2) (VelocityMoments.originRateTraceConstant 10 weight)
        (VelocityMoments.endpointRateTraceConstant 10 weight) (A₀ x) (AL x) (R₀ x) (RL x)
        10 x (φ x) (deriv φ x) ≤ 100 ∧
      spatialNonlinearCoefficient (1 / 2) (VelocityMoments.originRateTraceConstant 10 weight)
          (VelocityMoments.endpointRateTraceConstant 10 weight) (A₀ x) (AL x) (R₀ x) (RL x)
          10 x (ψ x) (deriv ψ x) +
        spatialCrossCoefficient 18 (envelope x) (ψ x) (comparisonPsi x) ≤ 100 :=
  ⟨spatialNonlinearCoefficient_vorticity_le hQ.origin_trace_le hQ.endpoint_trace_le hx,
    spatialNonlinearCoefficient_derivative_add_cross_le
      hQ.origin_trace_le hQ.endpoint_trace_le hx⟩

end DeGregorio.Stability.EvolvedSpatial
