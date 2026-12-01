/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Fourier.HilbertTransform.LogPotential.PiecewisePolynomial
public import DeGregorio.Profiles.Approximation.Error

/-!
# Exact finite panels for the Hermite velocity and principal value

The formulas hold for every shared slope vector, including the rational candidate.
The principal value is converted to an absolutely convergent derivative-log integral.
Its finite sum is valid even when the evaluation point is a knot or support endpoint.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis CAS.Splines
open CAS.Analysis
open scoped Topology

open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual

/-- The physical Hermite polynomial on each of the 8000 positive panels. -/
def profilePanel (slopes : Fin 8001 → ℝ) (i : Fin 8000) : Polynomial ℝ :=
  ((referenceInput slopes).polynomialData referenceMesh).piece i

/-- The normalized velocity is a finite sum of polynomial-log endpoint formulas. -/
theorem interpolatedVelocity_eq_panels (slopes : Fin 8001 → ℝ) (x : ℝ) :
    interpolatedVelocity slopes x =
      Real.pi⁻¹ * ∑ i : Fin 8000,
        (polynomialLogPanel (profilePanel slopes i)
            (referenceMesh.panelLeft i) (referenceMesh.panelRight i) x -
          polynomialLogPanel (profilePanel slopes i)
            (referenceMesh.panelLeft i) (referenceMesh.panelRight i) (-x)) := by
  rw [interpolatedVelocity_eq_log_potential slopes x]
  apply congrArg (fun v : ℝ ↦ Real.pi⁻¹ * v)
  have h := integral_log_mul_eq_sum_panels referenceMesh (profilePanel slopes)
    (f := interpolatedProfile slopes) (s := -1) (x := x) referenceMesh_endpoints.1
    (by rw [referenceMesh_endpoints.2]; norm_num)
    (fun y ↦ by simpa only [neg_one_mul] using odd_interpolatedProfile slopes y)
    (fun y hy ↦ interpolatedProfile_eq_zero slopes
      (by rw [referenceMesh_endpoints.2] at hy; exact hy.le.trans (le_abs_self y)))
    (fun i y hy ↦ (referenceInput slopes).compactOddProfile_eq_piece referenceMesh
      referenceMesh_endpoints.1 (referenceInput_endpoints slopes).1 i ⟨hy.1.le, hy.2.le⟩)
    (integrable_log_sub_mul
      (exists_lipschitzWith_interpolatedProfile slopes).choose_spec.continuous
      (hasCompactSupport_interpolatedProfile slopes) x)
  simpa only [neg_one_mul, sub_eq_add_neg] using h

/-- Oddness makes the totalized classical derivative even, including exceptional points. -/
private theorem even_deriv_interpolatedProfile (slopes : Fin 8001 → ℝ) :
    Function.Even (deriv (interpolatedProfile slopes)) := by
  intro y
  have h := deriv_comp_neg (f := interpolatedProfile slopes) (x := y)
  have heq : (fun z ↦ interpolatedProfile slopes (-z)) =
      (fun z ↦ -interpolatedProfile slopes z) :=
    funext (odd_interpolatedProfile slopes)
  rw [heq, deriv.fun_neg] at h
  exact neg_injective h.symm

/-- The derivative vanishes strictly outside the support; the endpoints are excluded. -/
private theorem deriv_interpolatedProfile_eq_zero (slopes : Fin 8001 → ℝ) {y : ℝ}
    (hy : 10 < y) : deriv (interpolatedProfile slopes) y = 0 := by
  have heq : interpolatedProfile slopes =ᶠ[𝓝 y] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds hy] with z hz
    exact interpolatedProfile_eq_zero slopes (hz.le.trans (le_abs_self z))
  rw [heq.deriv_eq, deriv_const]

/-- On an open panel the classical derivative is the polynomial derivative. -/
theorem deriv_interpolatedProfile_eq_panel (slopes : Fin 8001 → ℝ) (i : Fin 8000)
    {y : ℝ} (hy : y ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    deriv (interpolatedProfile slopes) y = (profilePanel slopes i).derivative.eval y := by
  have heq : interpolatedProfile slopes =ᶠ[𝓝 y] (profilePanel slopes i).eval := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
    exact (referenceInput slopes).compactOddProfile_eq_piece referenceMesh
      referenceMesh_endpoints.1 (referenceInput_endpoints slopes).1 i ⟨hz.1.le, hz.2.le⟩
  rw [heq.deriv_eq, Polynomial.deriv]

/-- The logarithmic derivative convolution is absolutely integrable at every evaluation point. -/
private theorem integrable_log_mul_deriv_interpolatedProfile (slopes : Fin 8001 → ℝ) (x : ℝ) :
    Integrable (fun y ↦ Real.log (x - y) * deriv (interpolatedProfile slopes) y) := by
  have h := integrable_log_mul_of_bounded_compactSupport
    ((stronglyMeasurable_deriv (interpolatedProfile slopes)).comp_measurable
      (measurable_const.sub measurable_id))
    ((hasCompactSupport_interpolatedProfile slopes).deriv.comp_homeomorph
      (Homeomorph.subLeft x))
    (fun _ ↦ norm_deriv_le_of_lipschitz
      (exists_lipschitzWith_interpolatedProfile slopes).choose_spec)
  simpa only [Function.comp_def, Pi.sub_apply, id_eq, sub_sub_cancel] using h.comp_sub_left x

/-- The principal value is a finite log-panel sum, including singular panels. -/
theorem hilbertPV_interpolatedProfile_eq_panels (slopes : Fin 8001 → ℝ) (x : ℝ) :
    hilbertPV (interpolatedProfile slopes) x =
      Real.pi⁻¹ * ∑ i : Fin 8000,
        (polynomialLogPanel (profilePanel slopes i).derivative
            (referenceMesh.panelLeft i) (referenceMesh.panelRight i) x +
          polynomialLogPanel (profilePanel slopes i).derivative
            (referenceMesh.panelLeft i) (referenceMesh.panelRight i) (-x)) := by
  rw [hilbertPV_eq_integral_log_mul_deriv_of_lipschitzWith
    (exists_lipschitzWith_interpolatedProfile slopes).choose_spec
    (hasCompactSupport_interpolatedProfile slopes)]
  have htranslate :
      (∫ t, Real.log t * deriv (interpolatedProfile slopes) (x - t)) =
        ∫ y, Real.log (x - y) * deriv (interpolatedProfile slopes) y := by
    simpa only [sub_sub_cancel] using
      (integral_sub_left_eq_self
        (fun y ↦ Real.log (x - y) * deriv (interpolatedProfile slopes) y) volume x)
  rw [htranslate]
  apply congrArg (fun v : ℝ ↦ Real.pi⁻¹ * v)
  have h := integral_log_mul_eq_sum_panels referenceMesh
    (fun i ↦ (profilePanel slopes i).derivative)
    (f := deriv (interpolatedProfile slopes)) (s := 1) (x := x) referenceMesh_endpoints.1
    (by rw [referenceMesh_endpoints.2]; norm_num)
    (fun y ↦ by simpa only [one_mul] using even_deriv_interpolatedProfile slopes y)
    (fun y hy ↦ deriv_interpolatedProfile_eq_zero slopes
      (by simpa only [referenceMesh_endpoints.2] using hy))
    (fun i _ hy ↦ deriv_interpolatedProfile_eq_panel slopes i hy)
    (integrable_log_mul_deriv_interpolatedProfile slopes x)
  simpa only [one_mul] using h

end DeGregorio.Certificates.Residual
