/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Profiles.Perturbations.Velocity
public import DeGregorio.Profiles.NonlinearWeightBounds.Derivative
public import DeGregorio.Profiles.NonlinearWeightBounds.Transition
public import DeGregorio.LinearStability.Estimates.SpatialNonlinearDomain
public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment

/-!
# Integrability of the spatial nonlinear production

Perturbation energy controls the transport and coefficient factors. The
endpoint bounds imply the integrability needed to combine the vorticity and
derivative production terms. The coefficients are those of supplementary Section 10.2 of Chen,
Hou and Huang for the canonical profile.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 10.2, equations (10.15), (10.18) and (10.20), with
  the parameters `α₁ = 5.6` and `α₂ = 500` of Section 11.
-/

/-!
## Spatial nonlinear coefficients for the canonical profile

The transport estimate uses whichever endpoint gives the smaller coefficient.
We retain that spatial dependence in the production bound. Uniform bounds below
serve only to justify integrability; their constants are deliberately not used
to close the stability argument.

The curvature term combines the mixed pointwise envelope with the comparison
weight for the Hilbert transform, as in (10.19) of the supplementary material. The Young
parameter is `b₃ = 18`, where Chen, Hou and Huang take `b₃ = 10` in (10.20); the spatial margin
checked for the canonical weights uses `18`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace DeGregorio.Stability.SpatialNonlinear

open Profiles _root_.DeGregorio.LinearStability TimeDerivative.Coercivity
open MixedMoment VelocityMoments

local notation "f₀" => interpolatedProfile exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f₀

/-- The smaller of the two endpoint transport bounds. The values `3/2` and `1/2`
of `a` correspond to the vorticity and derivative energy densities. -/
def transportCoefficient (a : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  spatialNonlinearCoefficient a (originRateTraceConstant 10 weight)
    (endpointRateTraceConstant 10 weight) (√((28 / 5) / interiorXi x))
    (√(500 / endpointXi x)) (2 / 5 * √(28 / 5 : ℝ) * x ^ (3 / 2 : ℝ))
    (2 / 3 * √(500 : ℝ) * (10 - x) ^ (1 / 2 : ℝ)) 10 x (w x) (deriv w x)

/-- The curvature coefficient after the weighted Hilbert estimate and Young's
inequality. Both the mixed envelope and the weight ratio remain spatial. -/
def crossCoefficient (x : ℝ) : ℝ :=
  spatialCrossCoefficient 18 (envelope x) (ψ x) (comparisonPsi x)

/-- Measurability of the weight suffices for its spatial transport coefficient. -/
private theorem measurable_transportCoefficient (a : ℝ) {w : ℝ → ℝ} (hw : Measurable w) :
    Measurable (transportCoefficient a w) := by
  unfold transportCoefficient spatialNonlinearCoefficient endpointNonlinearCoefficient
    interiorXi endpointXi
  fun_prop

/-- The curvature coefficient is measurable on the real line. -/
private theorem measurable_crossCoefficient : Measurable crossCoefficient := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_interpolatedProfile exactSlopes
  have hf := hK.continuous.measurable
  unfold crossCoefficient spatialCrossCoefficient envelope interiorXi endpointXi
    derivativeEnergyWeight comparisonPsi
  fun_prop

/-- Every term in the transport coefficient is nonnegative on the support. -/
private theorem transportCoefficient_nonneg {a : ℝ} (ha : 0 ≤ a) (w : ℝ → ℝ)
    {x : ℝ} (hx : x ∈ Ioo 0 10) : 0 ≤ transportCoefficient a w x := by
  have hx0 := hx.1.le
  have hxL := (sub_pos.mpr hx.2).le
  exact spatialNonlinearCoefficient_nonneg ha (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (by positivity) (by positivity)

/-- The logarithmic weight bound makes the minimum of the two endpoint
coefficients uniformly bounded. This supplies a majorant for integration. -/
private theorem exists_bound_transportCoefficient {a B : ℝ} {w : ℝ → ℝ} (ha : 0 ≤ a)
    (hw : ∀ x ∈ Ioo 0 10, 0 < w x)
    (hlog : ∀ x ∈ Ioo 0 10, min x (10 - x) * |deriv w x| ≤ B * w x) :
    ∃ M : ℝ, ∀ x ∈ Ioo 0 10, |transportCoefficient a w x| ≤ M := by
  let K₀ := √(28 / 5 : ℝ) * (10 : ℝ) ^ (3 / 2 : ℝ)
  let KL := √(500 : ℝ) * (10 : ℝ) ^ (1 / 2 : ℝ)
  let Γ := originRateTraceConstant 10 weight + endpointRateTraceConstant 10 weight
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  have hKL : 0 ≤ KL := by dsimp [KL]; positivity
  have hγ₀ : 0 ≤ originRateTraceConstant 10 weight := Real.sqrt_nonneg _
  have hγL : 0 ≤ endpointRateTraceConstant 10 weight := Real.sqrt_nonneg _
  refine ⟨(Γ + (K₀ + KL)) * (a + B / 2), ?_⟩
  intro x hx
  have hx0 := hx.1.le
  have hxL := (sub_pos.mpr hx.2).le
  have hleft : √(28 / 5 : ℝ) * x ^ (3 / 2 : ℝ) ≤ K₀ :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx.1.le hx.2.le (by norm_num)) (Real.sqrt_nonneg _)
  have hright : √(500 : ℝ) * (10 - x) ^ (1 / 2 : ℝ) ≤ KL :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (sub_pos.mpr hx.2).le (by linarith [hx.1])
        (by norm_num)) (Real.sqrt_nonneg _)
  have hR₀ : 2 / 5 * √(28 / 5 : ℝ) * x ^ (3 / 2 : ℝ) ≤ K₀ := by
    have hp : 0 ≤ √(28 / 5 : ℝ) * x ^ (3 / 2 : ℝ) := by positivity
    nlinarith
  have hRL : 2 / 3 * √(500 : ℝ) * (10 - x) ^ (1 / 2 : ℝ) ≤ KL := by
    have hp : 0 ≤ √(500 : ℝ) * (10 - x) ^ (1 / 2 : ℝ) := by positivity
    nlinarith
  rw [abs_of_nonneg (transportCoefficient_nonneg ha w hx)]
  exact spatialNonlinearCoefficient_le_of_logBound hx ha (add_nonneg hγ₀ hγL)
    (add_nonneg hK₀ hKL) (le_add_of_nonneg_right hγL) (le_add_of_nonneg_left hγ₀)
    ((sqrt_div_interiorXi_le hx.1).trans
      (hleft.trans (le_add_of_nonneg_right hKL)))
    ((sqrt_div_endpointXi_le hx.2).trans
      (hright.trans (le_add_of_nonneg_left hK₀)))
    (hR₀.trans (le_add_of_nonneg_right hKL))
    (hRL.trans (le_add_of_nonneg_left hK₀)) (hw x hx) (hlog x hx)

/-- A coarse uniform envelope bound, used only for integral domains. -/
private theorem envelope_sq_le {x : ℝ} (hx : x ∈ Ioo 0 10) :
    envelope x ^ 2 ≤ 5000 := by
  have hξ₀ : 0 ≤ interiorXi x := by unfold interiorXi; have := hx.1; positivity
  have hξL : (1 / 10 : ℝ) ≤ endpointXi x := by
    have hrec : (1 / 10 : ℝ) ≤ 1 / (10 - x) :=
      one_div_le_one_div_of_le (sub_pos.mpr hx.2) (by linarith [hx.1])
    unfold endpointXi
    exact hrec.trans (le_add_of_nonneg_right (by have := sub_pos.mpr hx.2; positivity))
  have hs := multiplier_sum_pos hx
  have hlower : (1 / 5000 : ℝ) ≤ interiorXi x / (28 / 5) + endpointXi x / 500 := by
    linarith
  unfold envelope
  rw [Real.sq_sqrt (one_div_nonneg.mpr hs.le), div_le_iff₀ hs]
  linarith

/-- The spatial curvature coefficient is nonnegative. -/
private theorem crossCoefficient_nonneg {x : ℝ} (hx : x ∈ Ioo 0 10) :
    0 ≤ crossCoefficient x := by
  have hψ := derivativeEnergyWeight_pos hx (interpolatedProfile_exactSlopes_neg hx)
  have hw : 0 < comparisonPsi x := by unfold comparisonPsi; positivity
  unfold crossCoefficient spatialCrossCoefficient
  positivity

/-- A coarse curvature bound supplies integrability without discarding the
spatial coefficient in the production theorem. -/
private theorem crossCoefficient_le {x : ℝ} (hx : x ∈ Ioo 0 10) :
    crossCoefficient x ≤ 405 := by
  have hψ := derivativeEnergyWeight_pos hx (interpolatedProfile_exactSlopes_neg hx)
  have hw : 0 < comparisonPsi x := by unfold comparisonPsi; positivity
  have hratio : ψ x / comparisonPsi x ≤ (1225 / 388 : ℝ) :=
    (derivativeEnergyWeight_div_comparisonPsi_exactSlopes_le hx).trans
      (div_le_self (by norm_num) (le_add_of_nonneg_right (by positivity)))
  have hleft : 18 * comparisonPsi x / ψ x ≤ 18 := by
    rw [div_le_iff₀ hψ]
    exact mul_le_mul_of_nonneg_left
      (comparisonPsi_le_derivativeEnergyWeight_exactSlopes hx) (by norm_num)
  have hright : envelope x ^ 2 * ψ x / (4 * 18 * comparisonPsi x) ≤
      (5000 / 72 : ℝ) * (1225 / 388) := by
    calc
      _ = (envelope x ^ 2 / 72) * (ψ x / comparisonPsi x) := by ring
      _ ≤ (5000 / 72 : ℝ) * (1225 / 388) :=
        mul_le_mul (div_le_div_of_nonneg_right (envelope_sq_le hx) (by norm_num))
          hratio (div_nonneg hψ.le hw.le) (by norm_num)
  change 18 * comparisonPsi x / ψ x +
    envelope x ^ 2 * ψ x / (4 * 18 * comparisonPsi x) ≤ _
  linarith

end DeGregorio.Stability.SpatialNonlinear
end
end

/-!
## Integral domains for the spatial nonlinear estimate

Finite paper energy controls the two quadratic densities. Bounded spatial
coefficients preserve their integrability, including at the singular endpoints.
For the curvature cross term, the weighted Young majorant supplies the domain
directly from the Hilbert comparison and the mixed pointwise envelope.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set PDE.Analysis

namespace DeGregorio.Stability.SpatialNonlinear

open Profiles _root_.DeGregorio.LinearStability TimeDerivative.Coercivity
open MixedMoment

local notation "f₀" => interpolatedProfile exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f₀

/-- A finite quadratic density remains integrable after multiplication by the
spatial transport coefficient. -/
theorem integrable_transport_density {a B : ℝ} {w q : ℝ → ℝ}
    (ha : 0 ≤ a) (hwm : Measurable w) (hw : ∀ x ∈ Ioo 0 10, 0 < w x)
    (hlog : ∀ x ∈ Ioo 0 10, min x (10 - x) * |deriv w x| ≤ B * w x)
    (henergy : IntegrableOn (fun x ↦ q x ^ 2 * w x) (Ioo 0 10)) :
    IntegrableOn (fun x ↦ transportCoefficient a w x * q x ^ 2 * w x) (Ioo 0 10) := by
  obtain ⟨M, hM⟩ := exists_bound_transportCoefficient ha hw hlog
  simpa only [IntegrableOn, mul_assoc] using henergy.bdd_mul
    (measurable_transportCoefficient a hwm).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hM x hx)

variable {g : ℝ → ℝ}

local notation "q" => (fun x ↦ g x - f₀ x)
local notation "u" => hilbertPVVelocity q
local notation "c" => -u 10 / 10
local notation "E²" => weightedEnergySquared originCutoff rightCutoff f₀ q
local notation "E" => √E²

/-- The spatial curvature density is integrable whenever the derivative energy is. -/
theorem integrable_cross_density
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q) :
    IntegrableOn (fun x ↦ crossCoefficient x * deriv q x ^ 2 * ψ x) (Ioo 0 10) := by
  simpa only [IntegrableOn, mul_assoc] using henergy.derivative.bdd_mul
    measurable_crossCoefficient.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦
      show ‖crossCoefficient x‖ ≤ 405 by
        rw [Real.norm_eq_abs, abs_of_nonneg (crossCoefficient_nonneg hx)]
        exact crossCoefficient_le hx)

/-- The second summand of the weighted Young majorant has finite integral.
It is dominated by the full nonnegative curvature density. -/
theorem integrable_young_remainder
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q) :
    IntegrableOn (fun x ↦ envelope x ^ 2 * deriv q x ^ 2 * ψ x ^ 2 /
      (4 * 18 * comparisonPsi x)) (Ioo 0 10) := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_interpolatedProfile exactSlopes
  have hf := hK.continuous.measurable
  have hm : Measurable (fun x ↦ envelope x ^ 2 * deriv q x ^ 2 * ψ x ^ 2 /
      (4 * 18 * comparisonPsi x)) := by
    have he := measurable_envelope
    unfold derivativeEnergyWeight comparisonPsi
    fun_prop
  apply (integrable_cross_density henergy).mono_nonneg hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hw : 0 < comparisonPsi x := by unfold comparisonPsi; positivity
    positivity
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hψ := derivativeEnergyWeight_pos hx (interpolatedProfile_exactSlopes_neg hx)
    have hw : 0 < comparisonPsi x := by unfold comparisonPsi; positivity
    have he : crossCoefficient x * deriv q x ^ 2 * ψ x =
        18 * deriv q x ^ 2 * comparisonPsi x +
          envelope x ^ 2 * deriv q x ^ 2 * ψ x ^ 2 / (4 * 18 * comparisonPsi x) := by
      unfold crossCoefficient spatialCrossCoefficient
      have hψne := hψ.ne'
      have hwne := hw.ne'
      cas
    rw [he]
    exact le_add_of_nonneg_left (by positivity)

/-- The damping coefficients satisfy the spatial transport bounds. -/
private theorem nonlinear_coefficient_bounds
    (hg : ContDiff ℝ 2 g) (hgodd : Function.Odd g) (hgs : ∀ x, 10 ≤ x → g x = 0)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q)
    (huX : ∀ x ∈ Ioo 0 10, DifferentiableAt ℝ (deriv u) x)
    {x : ℝ} (hx : x ∈ Ioo 0 10) :
    |dampingCoefficient c c u (deriv u) weight (deriv weight) x| ≤
        transportCoefficient (3 / 2) weight x * E ∧
      |derivativeDampingCoefficient c u (deriv u) ψ (deriv ψ) x| ≤
        transportCoefficient (1 / 2) ψ x * E := by
  have htraces := normalization_trace_bounds (hg.of_le (by norm_num)) hgodd hgs henergy
  exact nonlinear_coefficients_le_spatial (weight_pos hx).ne'
    (derivativeEnergyWeight_pos hx (interpolatedProfile_exactSlopes_neg hx)).ne'
    (Real.sqrt_nonneg _) (hilbertPVVelocity_zero q) (by ring) htraces.1 htraces.2
    (abs_velocity_origin_difference_le hg hgodd hgs henergy huX hx)
    (abs_velocity_endpoint_difference_le hg hgodd hgs henergy huX hx)
    (by simpa only [hilbertPVVelocity_zero, sub_zero] using
      abs_velocity_origin_remainder_le hg hgodd hgs henergy huX ⟨hx.1.le, hx.2.le⟩)
    (abs_velocity_endpoint_remainder_le hg hgodd hgs henergy huX ⟨hx.1.le, hx.2.le⟩)

/-- Both transport integrals have finite domains. All coefficient bounds
come from the canonical profile and the perturbation energy. -/
theorem integrable_nonlinear_transport
    (hg : ContDiff ℝ 2 g) (hgodd : Function.Odd g) (hgs : ∀ x, 10 ≤ x → g x = 0)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q)
    (huX : ∀ x ∈ Ioo 0 10, DifferentiableAt ℝ (deriv u) x) :
    IntegrableOn (fun x ↦ dampingCoefficient c c u (deriv u) weight (deriv weight) x *
      q x ^ 2 * weight x) (Ioo 0 10) ∧
    IntegrableOn (fun x ↦ derivativeDampingCoefficient c u (deriv u) ψ (deriv ψ) x *
      deriv q x ^ 2 * ψ x) (Ioo 0 10) := by
  have hgc := hasCompactSupport_of_odd hgodd hgs
  have hψ : ∀ x ∈ Ioo 0 10, 0 < ψ x :=
    fun _ hx ↦ derivativeEnergyWeight_pos hx (interpolatedProfile_exactSlopes_neg hx)
  obtain ⟨M₀, hM₀⟩ := exists_bound_transportCoefficient (by norm_num : (0 : ℝ) ≤ 3 / 2)
    (fun _ hx ↦ weight_pos hx) (fun _ hx ↦ logBound_energyWeight_exactSlopes_four hx)
  obtain ⟨M₁, hM₁⟩ := exists_bound_transportCoefficient (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hψ (fun _ hx ↦ logBound_derivativeEnergyWeight_exactSlopes_three hx)
  obtain ⟨K, hK⟩ := exists_lipschitzWith_sub_canonical (hg.of_le (by norm_num)) hgc
  have hc := hgc.sub (hasCompactSupport_interpolatedProfile exactSlopes)
  have hum := (contDiff_one_hilbertPVVelocity_of_lipschitzWith_compactSupport
    hK hc).continuous.measurable
  have hφm := measurable_weight
  obtain ⟨Kf, hKf⟩ := exists_lipschitzWith_interpolatedProfile exactSlopes
  have hψm := measurable_derivativeEnergyWeight (L := (10 : ℝ)) hKf.continuous.measurable
  have hD₀ : Measurable (dampingCoefficient c c u (deriv u) weight (deriv weight)) := by
    unfold dampingCoefficient transportWeightDerivative transportProfile
    fun_prop
  have hD₁ : Measurable (derivativeDampingCoefficient c u (deriv u) ψ (deriv ψ)) := by
    unfold derivativeDampingCoefficient transportWeightDerivative transportProfile
    fun_prop
  constructor
  · simpa only [IntegrableOn, weight, mul_assoc] using henergy.vorticity.bdd_mul
      hD₀.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦
        ((nonlinear_coefficient_bounds hg hgodd hgs henergy huX hx).1).trans
          (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hM₀ x hx))
            (Real.sqrt_nonneg _)))
  · simpa only [IntegrableOn, mul_assoc] using henergy.derivative.bdd_mul
      hD₁.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦
        ((nonlinear_coefficient_bounds hg hgodd hgs henergy huX hx).2).trans
          (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hM₁ x hx))
            (Real.sqrt_nonneg _)))

/-- The curvature cross term is integrable by the same Young inequality
used to estimate it. No separate curvature or amplitude assumption is needed. -/
theorem integrable_nonlinear_cross
    (hg : ContDiff ℝ 2 g) (hgodd : Function.Odd g) (hgs : ∀ x, 10 ≤ x → g x = 0)
    (henergy : WeightedEnergyIntegrable originCutoff rightCutoff f₀ q) :
    IntegrableOn (fun x ↦ deriv (deriv u) x * q x * deriv q x * ψ x) (Ioo 0 10) := by
  have hcurv := integrable_velocity_curvature_comparisonPsi hg hgodd hgs henergy
  have hrem := integrable_young_remainder henergy
  obtain ⟨Kf, hKf⟩ := exists_lipschitzWith_interpolatedProfile exactSlopes
  have hgm := hg.continuous.measurable
  have hfm := hKf.continuous.measurable
  have hψm := measurable_derivativeEnergyWeight (L := (10 : ℝ)) hKf.continuous.measurable
  have hm : Measurable (fun x ↦ deriv (deriv u) x * q x * deriv q x * ψ x) := by
    fun_prop
  apply (((hcurv.const_mul 18).add hrem).const_mul E).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hψ := derivativeEnergyWeight_pos hx (interpolatedProfile_exactSlopes_neg hx)
  have hw : 0 < comparisonPsi x := by unfold comparisonPsi; positivity
  have hq := abs_sub_canonical_le_mixed_energy hg hgodd.map_zero (hgs 10 le_rfl) henergy hx
  simpa only [Real.norm_eq_abs, Pi.mul_apply, Pi.add_apply, mul_assoc] using
    abs_nonlinear_cross_le_young_density (v := deriv (deriv u) x) (qX := deriv q x)
      hψ.le hw (by norm_num : (0 : ℝ) < 18) (Real.sqrt_nonneg _) hq

end DeGregorio.Stability.SpatialNonlinear
end
end
