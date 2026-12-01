/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Calculus.Deriv.ProductRules
public import DeGregorio.LinearStability.Evolution.NonlinearDerivative

/-!
# Classical calculus for equal-rate transport residuals

For transport parameter one, matching each transport rate with its stretching rate
cancels the first-derivative cross terms in the spatial derivative of the linearized residual.
Differentiability of the profiles and their first derivatives at the evaluation point
suffices for this identity and for differentiability of the stationary and linearized residuals.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.4, the first line of (4.39), where `c̄_l = c̄_ω` removes the terms in `ω_x` from the
  derivative of the transport terms.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open scoped Topology

namespace DeGregorio.LinearStability

/-- At equal rates, all first-derivative cross terms cancel in the derivative
of the linearized residual. -/
theorem deriv_linearizedTransport_equal_rates
    {a c x : ℝ} {f v q u : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f x) (hfX : DifferentiableAt ℝ (deriv f) x)
    (hv : DifferentiableAt ℝ v x) (hvX : DifferentiableAt ℝ (deriv v) x)
    (hq : DifferentiableAt ℝ q x) (hqX : DifferentiableAt ℝ (deriv q) x)
    (hu : DifferentiableAt ℝ u x) (huX : DifferentiableAt ℝ (deriv u) x) :
    deriv (linearizedTransport 1 a a c c f v q u) x =
      -transportProfile a v x * deriv (deriv q) x +
        deriv (deriv v) x * q x + deriv (deriv u) x * f x -
        transportProfile c u x * deriv (deriv f) x := by
  have hq' := (hvX.hasDerivAt.const_add a).mul_sub_mul_cancel
    ((hasDerivAt_const_mul (x := x) a).add hv.hasDerivAt) hq.hasDerivAt hqX.hasDerivAt
  have hf' := (huX.hasDerivAt.const_add c).mul_sub_mul_cancel
    ((hasDerivAt_const_mul (x := x) c).add hu.hasDerivAt) hf.hasDerivAt hfX.hasDerivAt
  have heq : linearizedTransport 1 a a c c f v q u =
      fun y ↦ ((a + deriv v y) * q y - (a * y + v y) * deriv q y) +
        ((c + deriv u y) * f y - (c * y + u y) * deriv f y) := by
    funext y
    simp only [linearizedTransport, one_mul]
    ring
  rw [heq]
  convert (hq'.add hf').deriv using 1
  simp only [transportProfile, Pi.add_apply]
  ring

/-- Interior C² jets suffice to differentiate the stationary residual. -/
theorem differentiableAt_stationaryResidual_equal_rates
    {c x : ℝ} {q u : ℝ → ℝ}
    (hq : DifferentiableAt ℝ q x) (hqd : DifferentiableAt ℝ (deriv q) x)
    (hu : DifferentiableAt ℝ u x) (hud : DifferentiableAt ℝ (deriv u) x) :
    DifferentiableAt ℝ (stationaryResidual 1 c c q u) x := by
  unfold stationaryResidual
  fun_prop

/-- The linearized residual needs only the interior second jets. -/
theorem differentiableAt_linearizedTransport_equal_rates
    {a c x : ℝ} {f v q u : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f x) (hfd : DifferentiableAt ℝ (deriv f) x)
    (hv : DifferentiableAt ℝ v x) (hvd : DifferentiableAt ℝ (deriv v) x)
    (hq : DifferentiableAt ℝ q x) (hqd : DifferentiableAt ℝ (deriv q) x)
    (hu : DifferentiableAt ℝ u x) (hud : DifferentiableAt ℝ (deriv u) x) :
    DifferentiableAt ℝ (linearizedTransport 1 a a c c f v q u) x := by
  unfold linearizedTransport
  fun_prop

end DeGregorio.LinearStability
