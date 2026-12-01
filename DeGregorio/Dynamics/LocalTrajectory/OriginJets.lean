/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Calculus.Deriv.ProductRules
public import DeGregorio.Dynamics.LocalTrajectory.Traces

/-!
# Propagation of the second spatial jet at the origin

The H² trajectory has only C¹ vorticity globally. At the fixed zero of the
datum, however, the characteristic stretching formula gives one additional
derivative. The possibly rough derivative of the flow Jacobian is multiplied
by the vanishing datum. Continuity of that derivative is enough to propagate
the second jet at the origin, without asserting C² regularity in a neighborhood.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis PDE.Common
open scoped ContDiff Topology Sobolev

open SobolevSpace SobolevSpace.GraphSpace

namespace DeGregorio.Iteration

variable {B : NNReal} {T R : ℝ} {hT : 0 ≤ T}
  {F : C(Icc (0 : ℝ) T,
    supportedHkBaseBall 1 2 univ
      (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ) ⁻¹' Icc (-R) R) B)}
  {W₀ : W^{2,2}(ℝ^1)} {w₀ : ℝ → ℝ} {c w : ℝ → ℝ → ℝ}

/-- Smoothness of the initial first derivative propagates its differentiability
at the stationary zero, including both closed-time traces. This is a pointwise
second jet, not a claim of C² vorticity on an open neighborhood. -/
private theorem IsHkFrozenOutput.differentiableAt_deriv_origin_on_Icc
    (h : IsHkFrozenOutput hT F F W₀ w₀ c w) (hpos : 0 < T)
    (hw₀ : ContDiff ℝ 2 w₀) (hzero : w₀ 0 = 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    DifferentiableAt ℝ (deriv (fun x ↦ w x t)) 0 := by
  obtain ⟨X, Y, hX₀, hX', hXc, hYc, hYX, hXY, _, hgrowth⟩ :=
    exists_hkCurve_hilbert_eulerian_coordinates hT F
  have hchar : HkForwardCharacteristics hT F c X :=
    ⟨h.coefficient_continuous, h.hilbert_pair, h.velocity_derivative,
      h.coefficient_bound, hX₀, hX', hXc⟩
  have hXzero : X 0 t = 0 := abs_eq_zero.mp <|
    le_antisymm (by simpa only [abs_zero, zero_mul] using hgrowth 0 t ht)
      (abs_nonneg _)
  have hYzero : Y 0 t = 0 := by simpa only [hXzero] using hYX 0 t ht
  let J : ℝ → ℝ := fun x ↦ Real.exp (∫ s in 0..t, c (X x s) s)
  have hJ : ContDiff ℝ 1 J := contDiff_one_hkCurve_jacobian_slice hT F hchar ht
  have hJne (x : ℝ) : J x ≠ 0 := Real.exp_ne_zero _
  have hderiv (x : ℝ) :
      deriv (fun y ↦ w y t) (X x t) = deriv w₀ x + w₀ x * deriv J x / J x :=
    h.spatial_deriv_eq_along_characteristic hpos hchar x ht
  let G : ℝ → ℝ := fun x ↦ deriv w₀ x + w₀ x * (deriv J x / J x)
  have hGc : DifferentiableAt ℝ G 0 := by
    have hq : ContinuousAt (fun x ↦ deriv J x / J x) 0 :=
      (hJ.continuous_deriv le_rfl).continuousAt.div hJ.continuous.continuousAt (hJne 0)
    exact (hw₀.differentiable_deriv_two 0).add
      (hasDerivAt_mul_of_zero_of_continuousAt
        ((hw₀.differentiable two_ne_zero) 0).hasDerivAt hq hzero).differentiableAt
  have hYd : DifferentiableAt ℝ (fun x ↦ Y x t) 0 :=
    (hasDerivAt_hkCurve_inverse_space hT F h.velocity_derivative hX₀ hX'
      hYc hXY 0 t ht).differentiableAt
  have hf : deriv (fun x ↦ w x t) = fun x ↦ G (Y x t) := by
    funext x
    have hd := hderiv (Y x t)
    rw [hXY x t ht] at hd
    simpa only [G, mul_div_assoc] using hd
  rw [hf]
  have hGat : DifferentiableAt ℝ G (Y 0 t) := by simpa only [hYzero] using hGc
  convert hGat.comp 0 hYd using 1
  rfl

/-- Reciprocal normalization retains the pointwise second origin jet of the
constructed physical trajectory. -/
theorem IsHkFrozenOutput.normalized_differentiableAt_deriv_origin_on_Icc
    (h : IsHkFrozenOutput hT F F W₀ w₀ c w) (hpos : 0 < T)
    (hw₀ : ContDiff ℝ 2 w₀) (hzero : w₀ 0 = 0)
    (n : LocalEndpointNormalization (hkCurveHilbertVelocity hT F) T)
    {τ : ℝ} (hτ : τ ∈ Icc 0 n.duration) :
    DifferentiableAt ℝ
      (deriv (fun x ↦ (dynamicallyRescaledFields n.data
        ⟨w, hkCurveHilbertVelocity hT F⟩).vorticity x τ)) 0 := by
  have heq : deriv (fun x ↦ (dynamicallyRescaledFields n.data
      ⟨w, hkCurveHilbertVelocity hT F⟩).vorticity x τ) =
      fun x ↦ deriv (fun y ↦ w y (n.data.physicalTime τ)) (n.data.spatialScale τ * x) :=
    funext fun x ↦ (h.normalized_hasDerivAt_vorticity n hτ x).deriv
  rw [heq]
  have hd : DifferentiableAt ℝ (deriv (fun y ↦ w y (n.data.physicalTime τ)))
      (n.data.spatialScale τ * 0) := by
    simpa only [mul_zero] using
      h.differentiableAt_deriv_origin_on_Icc hpos hw₀ hzero (n.time_mem hτ)
  convert hd.comp 0
    ((hasDerivAt_id 0).const_mul (n.data.spatialScale τ)).differentiableAt using 1
  rfl

end DeGregorio.Iteration
