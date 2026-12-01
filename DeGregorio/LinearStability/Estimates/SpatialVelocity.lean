/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Calculus.Deriv.EndpointRemainder
public import DeGregorio.LinearStability.Estimates.SpatialNonlinear
import CAS.ExactTactic

/-!
# Velocity remainders in the spatial nonlinear estimate

The endpoint derivative bounds give the velocity remainders of supplementary Lemma 10.4 of Chen, Hou
and Huang by integration. The factors `2/5` and `2/3` are retained: replacing them by a common rough
constant loses part of the margin needed by the stability estimate.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Lemma 10.4.
-/

@[expose] public section

noncomputable section

open Set PDE.Analysis

namespace DeGregorio.LinearStability

/-- Integrating the origin derivative estimate gives the `2/5` remainder
factor. Continuity at the origin suffices; its derivative need not be continuous. -/
theorem origin_velocity_remainder_le_of_derivative_bound
    {u uX : ℝ → ℝ} {x A E : ℝ} (hx : 0 ≤ x)
    (hu : ContinuousOn u (Icc 0 x))
    (hderiv : ∀ y ∈ Ioo 0 x, HasDerivAt u (uX y) y)
    (hbound : ∀ y ∈ Ioo 0 x, |uX y - uX 0| ≤ A * y ^ (3 / 2 : ℝ) * E) :
    |u x - u 0 - uX 0 * x| ≤
      (2 / 5 * A * x ^ (3 / 2 : ℝ)) * |x| * E := by
  have h := norm_sub_sub_smul_le_of_deriv_power_bound (m := uX 0) (C := A * E)
    hx (by norm_num : (-1 : ℝ) < 3 / 2) hu hderiv
    (fun y hy ↦ by
      simpa only [Real.norm_eq_abs, mul_assoc, mul_comm, mul_left_comm] using hbound y hy)
  simp only [Real.norm_eq_abs, smul_eq_mul] at h
  rw [Real.rpow_add_one' hx (by norm_num : (3 / 2 : ℝ) + 1 ≠ 0)] at h
  have heq :
      (A * E) / ((3 / 2 : ℝ) + 1) * (x ^ (3 / 2 : ℝ) * x) =
        (2 / 5 * A * x ^ (3 / 2 : ℝ)) * |x| * E := by
    rw [abs_of_nonneg hx]
    cas
  simpa only [mul_comm x (uX 0)] using h.trans_eq heq

/-- The endpoint derivative estimate gives the `2/3` remainder factor at the
right endpoint, with the distance written as `L - x`. -/
theorem endpoint_velocity_remainder_le_of_derivative_bound
    {u uX : ℝ → ℝ} {x L A E : ℝ} (hx : x ≤ L)
    (hu : ContinuousOn u (Icc x L))
    (hderiv : ∀ y ∈ Ioo x L, HasDerivAt u (uX y) y)
    (hbound : ∀ y ∈ Ioo x L, |uX y - uX L| ≤ A * (L - y) ^ (1 / 2 : ℝ) * E) :
    |u x - u L - uX L * (x - L)| ≤
      (2 / 3 * A * (L - x) ^ (1 / 2 : ℝ)) * |x - L| * E := by
  have h := norm_sub_sub_smul_le_of_deriv_power_bound_right (m := uX L) (C := A * E)
    hx (by norm_num : (-1 : ℝ) < 1 / 2) hu hderiv
    (fun y hy ↦ by
      simpa only [Real.norm_eq_abs, mul_assoc, mul_comm, mul_left_comm] using hbound y hy)
  simp only [Real.norm_eq_abs, smul_eq_mul] at h
  rw [Real.rpow_add_one' (sub_nonneg.mpr hx)
    (by norm_num : (1 / 2 : ℝ) + 1 ≠ 0)] at h
  have heq :
      (A * E) / ((1 / 2 : ℝ) + 1) * ((L - x) ^ (1 / 2 : ℝ) * (L - x)) =
        (2 / 3 * A * (L - x) ^ (1 / 2 : ℝ)) * |x - L| * E := by
    rw [abs_of_nonpos (sub_nonpos.mpr hx)]
    cas
  simpa only [mul_comm (x - L) (uX L)] using h.trans_eq heq

end DeGregorio.LinearStability
