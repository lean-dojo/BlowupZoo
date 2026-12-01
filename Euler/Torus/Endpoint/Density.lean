/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointDensity.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Velocities at one label: the time integral, the time mean, and density of smooth velocities

A displacement that vanishes at both ends of `[0, T]` is represented by its velocity, a path in
`L²((0, T]; E)` with time integral zero. The main result is `TorusEuler.closure_smooth_meanZero_L2`:
for `T > 0` and a Banach space `E`, the classes of smooth functions `g : ℝ → E` with `∫₀ᵀ g = 0` are
dense in the kernel of the time integral `TorusEuler.endpointIntegral`.
`Euler.Torus.Endpoint.L2Coercivity` and `Euler.Torus.Paper.MeanStatements` use it to pass from
smooth velocities to all velocities with time integral zero.

## Motivation

Lemma 4.1 of the paper is stated for displacements `z` in `H¹₀(I; ℝ³)`, the paths with square
integrable derivative that vanish at both ends of `I = [0, T]`, and its proof computes with
smooth paths and then says that integration and density give the identity (4.7). How is this
space represented, and which smooth paths are dense in it? Here a displacement is represented by
its velocity `v = z_t`, an element of `L²((0, T]; E)` with time integral zero. This module
provides the time integral, the subtraction of the time mean (the operator `Q` of Appendix A),
and the density statement. They serve Lemma 4.1 and, through the coercivity at one label,
Theorem 4.2.

## The idea

By the Cauchy-Schwarz inequality `‖∫₀ᵀ v‖ ≤ T^{1/2} ‖v‖` in `L²`, so the time integral is a
bounded linear map. Subtracting from `v` the constant path with value `T⁻¹ ∫₀ᵀ v` gives a path
with time integral zero, and leaves such paths unchanged. Smooth functions with compact support
are dense in `L²`. The subtraction of the mean is continuous, so it maps this dense set to a
dense subset of the paths with integral zero; and a smooth function minus a constant is smooth.

## Main results

* **definition** `TorusEuler.endpointIntegral`: the time integral `v ↦ ∫₀ᵀ v` as a bounded linear
  map from `L²((0, T]; E)` to `E`, for a real normed space `E`.
* **definition** `TorusEuler.endpointSubtractMean`: the bounded operator `v ↦ v - T⁻¹ ∫₀ᵀ v` on
  `L²((0, T]; E)`.
* **lemma** `TorusEuler.endpointIntegral_subtractMean`: for `T > 0` and a Banach space `E`, a
  path with its mean subtracted has time integral zero.
* **lemma** `TorusEuler.closure_smooth_meanZero_L2`: for `T > 0` and a Banach space `E`, the
  closure in `L²((0, T]; E)` of the classes of smooth functions `g : ℝ → E` with `∫₀ᵀ g = 0` is
  the kernel of the time integral.

## Relations

The module uses only Mathlib; the density of smooth compactly supported functions in `L²` is
`MeasureTheory.Lp.dense_hasCompactSupport_contDiff`. `Euler.Torus.Endpoint.L2Coercivity` and
`Euler.Torus.Paper.MeanStatements` use `closure_smooth_meanZero_L2` to extend the identity (4.7)
and the coercivity of Lemma 4.1 from smooth velocities to all velocities with time integral
zero. `Euler.Torus.Endpoint.AngularLeraySymbol` and `Euler.Torus.Endpoint.MixedProjection` use
`endpointSubtractMean` as the projection `Q`. The condition `endpointIntegral T v = 0` is the
form in which coercivity on paths of mean zero is stated in Lemma A.2
(`Euler.Torus.Endpoint.ConcreteInverses`, `Euler.Torus.Paper.AppendixAFreezingHolder`).

## What stays open

The module says nothing about the displacement: that the primitive of a velocity with time
integral zero vanishes at both ends, with the estimates (4.5), is proved in
`Euler.Torus.Endpoint.Primitive`. The dense class consists of functions that are smooth on the
whole line and have integral zero over `(0, T]`; their primitives vanish at `0` and `T` but need
not have compact support in the open interval.
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace TorusEuler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "timeMeasure" T => volume.restrict (Ioc (0 : ℝ) T)

/-- The time integral of a square integrable path is bounded by the square root of the length of
the time interval times the `L²` norm of the path. This is the Cauchy-Schwarz inequality. -/
theorem norm_timeIntegral_le {T : ℝ} (v : Lp E 2 (timeMeasure T)) :
    ‖∫ t, v t ∂timeMeasure T‖ ≤ (timeMeasure T).real univ ^ (1 / 2 : ℝ) * ‖v‖ := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (p := 1) (q := 2) (by norm_num) (Lp.aestronglyMeasurable v)
  rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable v), ENNReal.toReal_one,
    ENNReal.toReal_ofNat, show 1 / (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  have hfinite : eLpNorm v 2 (timeMeasure T) * (timeMeasure T) univ ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top (Lp.eLpNorm_ne_top v)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top _ _)).ne
  calc
    ‖∫ t, v t ∂timeMeasure T‖ ≤ (∫⁻ t, ‖v t‖ₑ ∂timeMeasure T).toReal := by
      simpa only [ofReal_norm] using norm_integral_le_lintegral_norm v
    _ ≤ (eLpNorm v 2 (timeMeasure T) * (timeMeasure T) univ ^ (1 / 2 : ℝ)).toReal :=
      ENNReal.toReal_mono hfinite h
    _ = _ := by rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, Lp.norm_def, measureReal_def, mul_comm]

/-- Time integration on the fixed-label velocity space: the bounded linear map that sends a
square integrable path `v` on `(0, T]` with values in `E` to `∫₀ᵀ v`. Its kernel is the space of
label velocities whose displacement `z(t) = ∫₀ᵗ v` vanishes at the final time, the condition
`z(T) = 0` of the endpoint problem; the coercivity hypotheses of Lemma A.2 are stated on this
kernel. Boundedness is `norm_timeIntegral_le`. -/
noncomputable def endpointIntegral (T : ℝ) : Lp E 2 (timeMeasure T) →L[ℝ] E := by
  let L : Lp E 2 (timeMeasure T) →ₗ[ℝ] E :=
    { toFun := fun v => ∫ t, v t ∂timeMeasure T
      map_add' := fun v w => by
        change (∫ t, (v + w) t ∂timeMeasure T) = _
        rw [integral_congr_ae (Lp.coeFn_add v w)]
        exact integral_add ((Lp.memLp v).integrable (by norm_num))
          ((Lp.memLp w).integrable (by norm_num))
      map_smul' := fun c v => by
        change (∫ t, (c • v) t ∂timeMeasure T) = _
        rw [integral_congr_ae (Lp.coeFn_smul c v)]
        exact integral_smul c (⇑v) }
  exact L.mkContinuous ((timeMeasure T).real univ ^ (1 / 2 : ℝ)) norm_timeIntegral_le

/-- The map `endpointIntegral T` is the integral over `(0, T]`. -/
@[simp] theorem endpointIntegral_apply (T : ℝ) (v : Lp E 2 (timeMeasure T)) :
    endpointIntegral T v = ∫ t, v t ∂timeMeasure T := rfl

/-- The total mass of Lebesgue measure restricted to `(0, T]` is `T`. -/
theorem timeMeasure_real_univ {T : ℝ} (hT : 0 ≤ T) :
    (timeMeasure T).real univ = T := by
  rw [measureReal_def, Measure.restrict_apply_univ, ← measureReal_def, Real.volume_real_Ioc_of_le hT,
    sub_zero]

/-- Subtract the constant path with value equal to the time average on `[0, T]`: the bounded
operator `v ↦ v - T⁻¹ ∫₀ᵀ v` on the square integrable paths on `(0, T]`. It is the operator `Q` of
Appendix A, which removes the time-independent field `c` from the equation; the symbol of the
projection `P Q` is built from it in `Euler.Torus.Endpoint.AngularLeraySymbol`. -/
noncomputable def endpointSubtractMean (T : ℝ) :
    Lp E 2 (timeMeasure T) →L[ℝ] Lp E 2 (timeMeasure T) :=
  ContinuousLinearMap.id ℝ _ - (Lp.constL 2 (timeMeasure T) ℝ).comp (T⁻¹ • endpointIntegral T)

/-- The operator `endpointSubtractMean T` subtracts from a path the constant path whose value is
the time integral of the path divided by `T`. -/
theorem endpointSubtractMean_apply (T : ℝ) (v : Lp E 2 (timeMeasure T)) :
    endpointSubtractMean T v = v - Lp.const 2 (timeMeasure T) (T⁻¹ • endpointIntegral T v) := by
  rfl

variable [CompleteSpace E]

/-- For `T > 0` and a Banach space `E`, every square integrable path on `(0, T]` with its time
mean subtracted has time integral zero. So `endpointSubtractMean T` maps into the kernel of the
time integral, which makes it a projection onto that kernel
(`Euler.Torus.Endpoint.AngularLeraySymbol`). The proof integrates the constant path: its
integral is `T` times its value. -/
theorem endpointIntegral_subtractMean {T : ℝ} (hT : 0 < T) (v : Lp E 2 (timeMeasure T)) :
    endpointIntegral T (endpointSubtractMean T v) = 0 := by
  rw [endpointSubtractMean_apply, map_sub]
  have hconst (c : E) : endpointIntegral T (Lp.const 2 (timeMeasure T) c) = T • c := by
    rw [endpointIntegral_apply, integral_congr_ae (Lp.coeFn_const 2 (timeMeasure T) c)]
    simp [Function.const, integral_const, timeMeasure_real_univ hT.le]
  rw [hconst, smul_smul, mul_inv_cancel₀ hT.ne', one_smul, sub_self]

/-- Smooth, zero-integral velocities are dense in the kernel of time integration: for `T > 0`
and a Banach space `E`, the closure in `L²((0, T]; E)` of the set of classes of smooth functions
`g : ℝ → E` with `∫₀ᵀ g = 0` is the kernel of `endpointIntegral T`. This is the density step in
the proof of Lemma 4.1: `Euler.Torus.Endpoint.L2Coercivity` and
`Euler.Torus.Paper.MeanStatements` extend the energy identity and the coercivity from smooth
velocities to all velocities with time integral zero. The proof approximates an element of the
kernel by smooth functions with compact support and subtracts their means; this operation is
continuous, fixes the kernel and keeps smoothness. -/
theorem closure_smooth_meanZero_L2 {T : ℝ} (hT : 0 < T) :
    closure {v : Lp E 2 (timeMeasure T) | ∃ g : ℝ → E, v =ᵐ[timeMeasure T] g ∧
      ContDiff ℝ ∞ g ∧ (∫ t, g t ∂timeMeasure T) = 0} =
      ((endpointIntegral (E := E) T).ker : Set (Lp E 2 (timeMeasure T))) := by
  apply le_antisymm
  · apply closure_minimal _ (endpointIntegral (E := E) T).isClosed_ker
    rintro v ⟨g, hvg, _, hg⟩
    change endpointIntegral T v = 0
    simpa only [endpointIntegral_apply, integral_congr_ae hvg] using hg
  · let S := {v : Lp E 2 (timeMeasure T) | ∃ g : ℝ → E, v =ᵐ[timeMeasure T] g ∧
        HasCompactSupport g ∧ ContDiff ℝ ∞ g}
    have hS : Dense S := Lp.dense_hasCompactSupport_contDiff (by norm_num)
    intro v hv
    have hv0 : endpointIntegral T v = 0 := hv
    have hfix : endpointSubtractMean T v = v := by simp [endpointSubtractMean_apply, hv0]
    have hclosure := mem_closure_image (endpointSubtractMean (E := E) T).continuous.continuousAt (hS v)
    rw [← hfix]
    apply closure_mono _ hclosure
    rintro u ⟨w, ⟨g, hwg, _, hg⟩, rfl⟩
    let c := T⁻¹ • endpointIntegral T w
    have hw : endpointSubtractMean T w =ᵐ[timeMeasure T] (fun t => g t - c) := by
      rw [endpointSubtractMean_apply]
      exact (Lp.coeFn_sub _ _).trans (hwg.sub (Lp.coeFn_const 2 (timeMeasure T) c))
    refine ⟨fun t => g t - c, hw, hg.sub contDiff_const, ?_⟩
    rw [← integral_congr_ae hw, ← endpointIntegral_apply]
    exact endpointIntegral_subtractMean hT w

end TorusEuler
