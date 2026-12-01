/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.SpatialNonlinear.Domain
public import DeGregorio.Stability.Forcing.Energy
public import DeGregorio.Stability.Bootstrap.SpatialMargins
public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments.Bounds

/-!
# The cubic spatial nonlinear estimate

The transport decomposition exposes endpoint cancellation. A supplied
coefficient bound controls both energy densities and yields a cubic
production estimate; the certified spatial bound gives the application. The spatial estimate
is (10.21) of the supplementary material of Chen, Hou and Huang.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Sections 10.2 and 10.3, equations (10.11) to (10.21).
-/

/-!
## Spatial nonlinear production for the perturbation

The perturbation is a compact odd solution slice minus the canonical spline.
Its velocity is the normalized Hilbert primitive. Finite paper energy supplies
the pointwise envelope and every integral domain used below; the velocity
differences and remainders follow from the weighted Hilbert estimates.

The result retains the spatial coefficients of supplementary (10.21). Closing
the bootstrap still requires the certified spatial margin against linear
damping and forcing. No uniform cubic constant is substituted for that margin.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set PDE.Analysis

namespace DeGregorio.Stability.SpatialNonlinear

open Profiles _root_.DeGregorio.LinearStability TimeDerivative.Coercivity
open MixedMoment Certificates

local notation "f₀" => interpolatedProfile exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f₀

variable {g : ℝ → ℝ}

local notation "q" => (fun x ↦ g x - f₀ x)
local notation "u" => hilbertPVVelocity q
local notation "c" => -u 10 / 10
local notation "E²" => weightedEnergySquared originCutoff rightCutoff f₀ q
local notation "E" => √E²

/-- Finite paper energy gives the two transport-density domains used in the spatial estimate. -/
private theorem integrable_transport_densities
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q) :
    IntegrableOn (fun x ↦ transportCoefficient (3 / 2) weight x * q x ^ 2 * weight x)
      (Ioo 0 10) ∧
      IntegrableOn (fun x ↦ transportCoefficient (1 / 2) ψ x * deriv q x ^ 2 * ψ x)
        (Ioo 0 10) := by
  have hψ : ∀ x ∈ Ioo 0 10, 0 < ψ x :=
    fun _ hx ↦ derivativeEnergyWeight_pos hx (interpolatedProfile_exactSlopes_neg hx)
  obtain ⟨Kf, hKf⟩ := exists_lipschitzWith_interpolatedProfile exactSlopes
  have hZ₁ := integrable_transport_density (by norm_num : (0 : ℝ) ≤ 3 / 2)
    measurable_weight (fun _ hx ↦ weight_pos hx)
    (fun _ hx ↦ logBound_energyWeight_exactSlopes_four hx) henergy.vorticity
  have hZ₂ := integrable_transport_density (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (measurable_derivativeEnergyWeight (L := (10 : ℝ)) hKf.continuous.measurable) hψ
    (fun _ hx ↦ logBound_derivativeEnergyWeight_exactSlopes_three hx) henergy.derivative
  exact ⟨hZ₁, hZ₂⟩

/-- The perturbation satisfies the spatial nonlinear energy estimate.
The only solution inputs are its regularity, symmetry, support, finite energy,
and differentiability of the Hilbert velocity derivative in the open support. -/
private theorem nonlinearEnergyProduction_le
    (hg : ContDiff ℝ 2 g) (hgodd : Function.Odd g) (hgs : ∀ x, 10 ≤ x → g x = 0)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q)
    (huX : ∀ x ∈ Ioo 0 10, DifferentiableAt ℝ (deriv u) x) :
    nonlinearEnergyProduction 10 energyMix c u (deriv u) (deriv (deriv u))
      q (deriv q) weight (deriv weight) ψ (deriv ψ) ≤
      E * (∫ x in Ioo 0 10, transportCoefficient (3 / 2) weight x * q x ^ 2 * weight x) +
        energyMix * E * ∫ x in Ioo 0 10,
          (transportCoefficient (1 / 2) ψ x + crossCoefficient x) * deriv q x ^ 2 * ψ x := by
  have hψ : ∀ x ∈ Ioo 0 10, 0 < ψ x :=
    fun _ hx ↦ derivativeEnergyWeight_pos hx (interpolatedProfile_exactSlopes_neg hx)
  have hw : ∀ x ∈ Ioo 0 10, 0 < comparisonPsi x := by
    intro x _
    unfold comparisonPsi
    positivity
  have htraces := normalization_trace_bounds (hg.of_le (by norm_num)) hgodd hgs henergy
  have hN := integrable_nonlinear_transport hg hgodd hgs henergy huX
  obtain ⟨hZ₁, hZ₂⟩ := integrable_transport_densities henergy
  exact nonlinearEnergyProduction_le_spatial (b := 18)
    (by norm_num [energyMix]) (by norm_num) (Real.sqrt_nonneg _)
    (fun _ hx ↦ weight_pos hx) hψ hw (hilbertPVVelocity_zero q) (by ring)
    htraces.1 htraces.2
    (fun _ hx ↦ abs_velocity_origin_difference_le hg hgodd hgs henergy huX hx)
    (fun _ hx ↦ abs_velocity_endpoint_difference_le hg hgodd hgs henergy huX hx)
    (fun x hx ↦ by simpa only [hilbertPVVelocity_zero, sub_zero] using
      abs_velocity_origin_remainder_le hg hgodd hgs henergy huX ⟨hx.1.le, hx.2.le⟩)
    (fun _ hx ↦ abs_velocity_endpoint_remainder_le hg hgodd hgs henergy huX
      ⟨hx.1.le, hx.2.le⟩)
    (fun _ hx ↦ abs_sub_canonical_le_mixed_energy hg hgodd.map_zero
      (hgs 10 le_rfl) henergy hx)
    (integrable_velocity_curvature_comparisonPsi hg hgodd hgs henergy)
    (integrable_derivative_comparisonPsi hg hgodd hgs henergy)
    (integrable_young_remainder henergy)
    (integral_velocity_curvature_comparisonPsi_le hg hgodd hgs henergy)
    hN.1 hN.2 (integrable_nonlinear_cross hg hgodd hgs henergy) hZ₁ hZ₂

end DeGregorio.Stability.SpatialNonlinear
end
end

/-!
## The cubic bound from the spatial coefficients

Any common upper bound for the two spatial coefficients gives a cubic energy
bound. The coefficient estimate is an input, independent of how its numerical
certificate was obtained. Regularity, symmetry, support and finite energy
supply the analytic domains and velocity estimates for the perturbation.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set PDE.Analysis

namespace DeGregorio.Stability.SpatialNonlinear

open Profiles _root_.DeGregorio.LinearStability TimeDerivative.Coercivity
open MixedMoment Certificates

local notation "f₀" => interpolatedProfile exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f₀

variable {g : ℝ → ℝ}

local notation "q" => (fun x ↦ g x - f₀ x)
local notation "u" => hilbertPVVelocity q
local notation "c" => -u 10 / 10
local notation "E²" => weightedEnergySquared originCutoff rightCutoff f₀ q
local notation "E" => √E²

/-- A common bound for the vorticity and derivative coefficients controls
nonlinear production. Sharper coefficient certificates reuse the same integral proof. -/
private theorem nonlinearEnergyProduction_le_cubic_of_coefficients {C : ℝ}
    (hg : ContDiff ℝ 2 g) (hgodd : Function.Odd g) (hgs : ∀ x, 10 ≤ x → g x = 0)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q)
    (huX : ∀ x ∈ Ioo 0 10, DifferentiableAt ℝ (deriv u) x)
    (hcoeff : ∀ x ∈ Ioo 0 10,
      transportCoefficient (3 / 2) weight x ≤ C ∧
        transportCoefficient (1 / 2) ψ x + crossCoefficient x ≤ C) :
    nonlinearEnergyProduction 10 energyMix c u (deriv u) (deriv (deriv u))
      q (deriv q) weight (deriv weight) ψ (deriv ψ) ≤ C * E ^ 3 := by
  have hψ : ∀ x ∈ Ioo 0 10, 0 < ψ x :=
    fun _ hx ↦ derivativeEnergyWeight_pos hx (interpolatedProfile_exactSlopes_neg hx)
  obtain ⟨hZ₁, hZ₂⟩ := integrable_transport_densities henergy
  have hZ₃ := integrable_cross_density henergy
  have hsum : IntegrableOn (fun x ↦
      (transportCoefficient (1 / 2) ψ x + crossCoefficient x) * deriv q x ^ 2 * ψ x)
      (Ioo 0 10) := by
    refine (hZ₂.add hZ₃).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply]
    ring
  have h₀ : (∫ x in Ioo 0 10,
      transportCoefficient (3 / 2) weight x * q x ^ 2 * weight x) ≤
      C * ∫ x in Ioo 0 10, q x ^ 2 * weight x := by
    rw [← integral_const_mul]
    apply integral_mono_ae hZ₁ (henergy.vorticity.const_mul C)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h := (hcoeff x hx).1
    simpa only [transportCoefficient, weight, mul_assoc] using
      mul_le_mul_of_nonneg_right h (mul_nonneg (sq_nonneg (q x)) (weight_pos hx).le)
  have h₁ : (∫ x in Ioo 0 10,
      (transportCoefficient (1 / 2) ψ x + crossCoefficient x) * deriv q x ^ 2 * ψ x) ≤
      C * ∫ x in Ioo 0 10, deriv q x ^ 2 * ψ x := by
    rw [← integral_const_mul]
    apply integral_mono_ae hsum (henergy.derivative.const_mul C)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h := (hcoeff x hx).2
    simpa only [transportCoefficient, crossCoefficient, mul_assoc] using
      mul_le_mul_of_nonneg_right h (mul_nonneg (sq_nonneg (deriv q x)) (hψ x hx).le)
  have hEnonneg := weightedEnergySquared_nonneg originCutoff rightCutoff f₀ q
    (fun _ hx ↦ profileCombination_exactSlopes_neg hx)
    (fun _ hx ↦ interpolatedProfile_exactSlopes_neg hx)
  have hparts : (∫ x in Ioo 0 10, q x ^ 2 * weight x) +
      energyMix * (∫ x in Ioo 0 10, deriv q x ^ 2 * ψ x) = E² := rfl
  calc
    _ ≤ E * (∫ x in Ioo 0 10,
        transportCoefficient (3 / 2) weight x * q x ^ 2 * weight x) +
        energyMix * E * ∫ x in Ioo 0 10,
          (transportCoefficient (1 / 2) ψ x + crossCoefficient x) * deriv q x ^ 2 * ψ x :=
      nonlinearEnergyProduction_le hg hgodd hgs henergy huX
    _ ≤ E * (C * ∫ x in Ioo 0 10, q x ^ 2 * weight x) +
        energyMix * E * (C * ∫ x in Ioo 0 10, deriv q x ^ 2 * ψ x) :=
      add_le_add (mul_le_mul_of_nonneg_left h₀ (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left h₁ (mul_nonneg (by norm_num [energyMix])
          (Real.sqrt_nonneg _)))
    _ = C * E * E² := by rw [← hparts]; ring
    _ = C * E * E ^ 2 :=
      congrArg (fun y : ℝ ↦ C * E * y) (Real.sq_sqrt hEnonneg).symm
    _ = _ := by ring

end DeGregorio.Stability.SpatialNonlinear
end
end

/-!
## Full energy production with the spatial cubic bound

The spatial coefficients give the nonlinear constant `100`. Combining this
with linear damping and the norm of the reference residual gives the
rate used in the energy bootstrap. The two normalization moments and finite
energy of the canonical residual are proved. The two linear certificates and
the small residual norm remain explicit inputs.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set PDE.Analysis

namespace DeGregorio.Stability.SpatialNonlinear

open _root_.DeGregorio _root_.DeGregorio.LinearStability Profiles Certificates
open EvolvedSpatial TimeDerivative.Coercivity.MixedMoment

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "F" => stationaryResidual 1 c₀ c₀ f₀ u₀

variable {g : ℝ → ℝ}

local notation "q" => (fun x ↦ g x - f₀ x)
local notation "u" => hilbertPVVelocity q
local notation "c" => -u 10 / 10
local notation "E²" => weightedEnergySquared originCutoff rightCutoff f₀ q
local notation "E" => √E²

/-- The complete spatial production has cubic constant `100`. The residual
contributes its weighted norm times the perturbation energy. -/
theorem weightedEnergyProduction_le {error : ℝ}
    (hg : ContDiff ℝ 2 g) (hgodd : Function.Odd g) (hgs : ∀ x, 10 ≤ x → g x = 0)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q)
    (nonlocalCert : NonlocalCertificate c₀) (refinedCert : RefinedCertificate)
    (huX : ∀ x ∈ Ioo 0 10, DifferentiableAt ℝ (deriv u) x)
    (herror : √(weightedEnergySquared originCutoff rightCutoff f₀ F) ≤ error) :
    weightedEnergyProduction originCutoff rightCutoff f₀ q c₀ c u₀ u ≤
      -(energyDecay / 2) * E² + nonlinearCoefficient * E ^ 3 + error * E :=
  weightedEnergyProduction_le_of_nonlinear_bound hg hgodd hgs henergy
    nonlocalCert refinedCert
    (nonlinearEnergyProduction_le_cubic_of_coefficients hg hgodd hgs henergy huX
      (fun x hx ↦ by
        simpa only [transportCoefficient, crossCoefficient, TimeDerivative.Coercivity.weight,
          nonlinearCoefficient] using
          spatial_nonlinear_margins_of_momentIntegralBounds Moments.moment_integral_bounds hx))
    weightedEnergyIntegrable_stationaryResidual herror

end DeGregorio.Stability.SpatialNonlinear
end
end
