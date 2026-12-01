/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.LocalTrajectory.OriginJets

/-!
# Uniform origin bounds for the local solution

Differentiating the characteristic stretching identity expresses the first
vorticity derivative using the initial derivative and the logarithmic derivative
of the flow Jacobian. The existing H² flow bounds control both factors uniformly
in time. A C² compact datum vanishing at zero therefore gives a uniform linear
bound on the change from the origin slope, even though classical C² vorticity
has not been proved away from the origin.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis PDE.Common
open scoped Topology Sobolev
open SobolevSpace SobolevSpace.GraphSpace

namespace DeGregorio.Iteration

variable {B : NNReal} {T R : ℝ} {hT : 0 ≤ T}
  {F : C(Icc (0 : ℝ) T,
    supportedHkBaseBall 1 2 univ
      (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ) ⁻¹' Icc (-R) R) B)}
  {W₀ : W^{2,2}(ℝ^1)} {w₀ : ℝ → ℝ} {c w : ℝ → ℝ → ℝ}

/-- A compact C² datum vanishing at the origin gives one uniform linear bound
for the first spatial derivative of the physical output. -/
theorem IsHkFrozenOutput.exists_origin_deriv_bound
    (h : IsHkFrozenOutput hT F F W₀ w₀ c w) (hpos : 0 < T)
    (hw₀ : ContDiff ℝ 2 w₀) (hc₀ : HasCompactSupport w₀) (hzero : w₀ 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x,
      ‖deriv (fun y ↦ w y t) x - deriv w₀ 0‖ ≤ C * |x| := by
  obtain ⟨M, hM⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc₀ hw₀ two_ne_zero
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc₀.deriv
    (hw₀.deriv' (n := 1)) one_ne_zero
  obtain ⟨X, Y, hX₀, hX', hXc, _, hYX, hXY, hYLip, hgrowth⟩ :=
    exists_hkCurve_hilbert_eulerian_coordinates hT F
  have hchar : HkForwardCharacteristics hT F c X :=
    ⟨h.coefficient_continuous, h.hilbert_pair, h.velocity_derivative,
      h.coefficient_bound, hX₀, hX', hXc⟩
  let Q : ℝ := Real.exp (2 * (B : ℝ) * T)
  let D : ℝ := 2 * (B : ℝ) * T * Real.exp (4 * (B : ℝ) * T)
  have hQ : 0 ≤ Q := (Real.exp_pos _).le
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨((K : ℝ) + M * D * Q) * Q, by positivity, ?_⟩
  intro t ht x
  have hXzero : X 0 t = 0 := abs_eq_zero.mp <|
    le_antisymm (by simpa only [abs_zero, zero_mul] using hgrowth 0 t ht)
      (abs_nonneg _)
  have hYzero : Y 0 t = 0 := by simpa only [hXzero] using hYX 0 t ht
  have hYbound : |Y x t| ≤ Q * |x| := by
    have hb := (hYLip t ht).norm_sub_le x 0
    change ‖Y x t - Y 0 t‖ ≤ Real.exp (2 * (B : ℝ) * T) * ‖x - 0‖ at hb
    simpa only [hYzero, sub_zero, Real.norm_eq_abs] using hb
  let J : ℝ → ℝ := fun a ↦ Real.exp (∫ s in 0..t, c (X a s) s)
  have hJinv (a : ℝ) : ‖(J a)⁻¹‖ ≤ Q := by
    rw [show (J a)⁻¹ = Real.exp (∫ s in 0..t, -c (X a s) s) by
      rw [intervalIntegral.integral_neg, Real.exp_neg]]
    exact norm_exp_integral_flow_le (c := fun y s ↦ -c y s) (X := X)
      (fun y s ↦ by simpa only [norm_neg] using h.coefficient_bound y s) a t ht
  have hJderiv (a : ℝ) : ‖deriv J a‖ ≤ D :=
    norm_deriv_hkCurve_jacobian_le hT F hchar a t ht
  have hformula (a : ℝ) :
      deriv (fun y ↦ w y t) (X a t) =
        deriv w₀ a + w₀ a * deriv J a / J a :=
    h.spatial_deriv_eq_along_characteristic hpos hchar a ht
  have hformula' := hformula (Y x t)
  rw [hXY x t ht] at hformula'
  have hwb : ‖w₀ (Y x t)‖ ≤ (M : ℝ) * |Y x t| := by
    simpa only [hzero, sub_zero, Real.norm_eq_abs] using hM.norm_sub_le (Y x t) 0
  have hdb : ‖deriv w₀ (Y x t) - deriv w₀ 0‖ ≤ (K : ℝ) * |Y x t| := by
    simpa only [sub_zero, Real.norm_eq_abs] using hK.norm_sub_le (Y x t) 0
  rw [hformula', add_sub_right_comm]
  calc
    _ ≤ ‖deriv w₀ (Y x t) - deriv w₀ 0‖ +
        ‖w₀ (Y x t) * deriv J (Y x t) / J (Y x t)‖ := norm_add_le _ _
    _ ≤ (K : ℝ) * |Y x t| + ((M : ℝ) * |Y x t| * D) * Q := by
      apply add_le_add hdb
      rw [div_eq_mul_inv, norm_mul, norm_mul]
      exact mul_le_mul
        (mul_le_mul hwb (hJderiv _) (norm_nonneg _) (by positivity))
        (hJinv _) (norm_nonneg _) (by positivity)
    _ = ((K : ℝ) + M * D * Q) * |Y x t| := by ring
    _ ≤ ((K : ℝ) + M * D * Q) * (Q * |x|) :=
      mul_le_mul_of_nonneg_left hYbound (by positivity)
    _ = (((K : ℝ) + M * D * Q) * Q) * |x| := (mul_assoc _ _ _).symm

/-- Positive endpoint normalization preserves the uniform origin derivative
bound on its closed local interval. Its scale bound is proved by compactness. -/
theorem IsHkFrozenOutput.exists_normalized_origin_deriv_bound
    (h : IsHkFrozenOutput hT F F W₀ w₀ c w) (hpos : 0 < T)
    (hw₀ : ContDiff ℝ 2 w₀) (hc₀ : HasCompactSupport w₀) (hzero : w₀ 0 = 0)
    (n : LocalEndpointNormalization (hkCurveHilbertVelocity hT F) T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Icc 0 n.duration, ∀ x,
      ‖deriv (fun y ↦ (dynamicallyRescaledFields n.data
        ⟨w, hkCurveHilbertVelocity hT F⟩).vorticity y τ) x - deriv w₀ 0‖ ≤ C * |x| := by
  obtain ⟨C, hC, hbound⟩ := h.exists_origin_deriv_bound hpos hw₀ hc₀ hzero
  obtain ⟨L, hL⟩ := isCompact_univ.exists_bound_of_continuousOn
    n.continuous_spatialScale.continuousOn
  have hLzero := hL (⟨0, left_mem_Icc.mpr n.duration_pos.le⟩ :
    Icc (0 : ℝ) n.duration) (mem_univ _)
  have hLnonneg : 0 ≤ L := (norm_nonneg _).trans hLzero
  refine ⟨C * L, mul_nonneg hC hLnonneg, fun τ hτ x ↦ ?_⟩
  rw [(h.normalized_hasDerivAt_vorticity n hτ x).deriv]
  calc
    _ ≤ C * |n.data.spatialScale τ * x| :=
      hbound _ (n.time_mem hτ) _
    _ = C * (‖n.data.spatialScale τ‖ * |x|) := by rw [abs_mul, Real.norm_eq_abs]
    _ ≤ C * (L * |x|) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hL ⟨τ, hτ⟩ (mem_univ _)) (abs_nonneg _)) hC
    _ = (C * L) * |x| := (mul_assoc _ _ _).symm

end DeGregorio.Iteration
