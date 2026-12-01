/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Analysis.Approximation.Splines.PiecewisePolynomial
public import PDE.Fluid.DeGregorio.DynamicRescaling.Stationary
public import DeGregorio.LinearStability.Energy.DerivativeDomain
import Mathlib.MeasureTheory.Integral.Bochner.Set
import PDE.Analysis.Calculus.Deriv.ProductRules

/-!
# Differentiating the nonlinear transport residual

At equal rescaling rates and parameter `a = 1`, the two first-derivative
stretching terms cancel. The curvature interaction and the transported
second derivative are the two terms left in the derivative equation. The same
cancellation applies to cubic spline panels used in residual certificates.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Equations (4.2) and (4.5), and reference [3], the MATLAB codes.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace DeGregorio.LinearStability

section

/-!
## Cubic-panel residual

Equation (4.5) of Chen, Hou and Huang defines the residual
`F = (c_ω + u_x) ω - (c_l x + u) ω_x`. The normalization (4.2) has
`c_ω = c_l`. With that equality, the first derivative simplifies to
`F_x = u_xx ω - (c_l x + u) ω_xx`, as in line 39 of `Post_Processing/Fine_profile.m`
in their MATLAB codes.

The lemmas concern the polynomial extension of one panel of a `PolynomialSpline`,
with the velocity `u` and its derivative as arbitrary functions.
-/

open CAS.Splines
open PDE.Analysis

variable {panels smoothness : ℕ} {mesh : StrictKnotMesh panels}

/-- Equation (4.5) on a cubic panel, with the common rescaling coefficient from (4.2). -/
def cubicPanelResidual (spline : PolynomialSpline mesh 3 smoothness) (panel : Fin panels)
    (u ux : ℝ → ℝ) (c : ℝ) (x : ℝ) : ℝ :=
  (c + ux x) * polynomialJet 0 (spline.piece panel) x -
    (c * x + u x) * polynomialJet 1 (spline.piece panel) x

/-- Equal rescaling rates cancel the two first-derivative terms on each cubic panel. -/
theorem hasDerivAt_cubicPanelResidual
    (spline : PolynomialSpline mesh 3 smoothness) (panel : Fin panels)
    (u ux : ℝ → ℝ) (c uxx x : ℝ)
    (hu : HasDerivAt u (ux x) x) (hux : HasDerivAt ux uxx x) :
    HasDerivAt (cubicPanelResidual spline panel u ux c)
      (uxx * polynomialJet 0 (spline.piece panel) x -
        (c * x + u x) * polynomialJet 2 (spline.piece panel) x) x := by
  have hp := PolynomialSplineData.hasDerivAt_polynomialJet 0 (spline.piece panel) x
  have hp' := PolynomialSplineData.hasDerivAt_polynomialJet 1 (spline.piece panel) x
  have hB : HasDerivAt (fun y ↦ c * y + u y) (c + ux x) x := by
    convert (hasDerivAt_id x).const_mul c |>.add hu using 1
    · rfl
    · simp only [mul_one]
  exact (hux.const_add c).mul_sub_mul_cancel hB hp hp'

end

/-- With equal rates, the derivative of the nonlinear residual has only a
curvature interaction and a transport term. -/
private theorem deriv_stationaryResidual_equal_rates
    {c x : ℝ} {q u : ℝ → ℝ}
    (hq : DifferentiableAt ℝ q x) (hqX : DifferentiableAt ℝ (deriv q) x)
    (hu : DifferentiableAt ℝ u x) (huX : DifferentiableAt ℝ (deriv u) x) :
    deriv (stationaryResidual 1 c c q u) x =
      deriv (deriv u) x * q x - transportProfile c u x * deriv (deriv q) x := by
  have hB : HasDerivAt (fun y ↦ c * y + u y) (c + deriv u x) x := by
    convert ((hasDerivAt_id x).const_mul c).fun_add hu.hasDerivAt using 1 <;>
      simp only [id_eq, mul_one]
  convert (PDE.Analysis.HasDerivAt.mul_sub_mul_cancel
    (huX.hasDerivAt.const_add c) hB hq.hasDerivAt hqX.hasDerivAt).deriv using 1
  · congr 1
    funext y
    simp only [stationaryResidual, one_mul]
  · simp only [transportProfile]

/-- A derivative transport domain and an integrable curvature interaction make
its residual pairing integrable. No positivity of the weight is required here. -/
theorem integrable_deriv_stationaryResidual_mul
    {L c : ℝ} {q u ψ : ℝ → ℝ}
    (hq : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ q x)
    (hu : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ u x)
    (huX : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (deriv u) x)
    (hd : DerivativeTransportDomain L c u q ψ)
    (hcross : IntegrableOn
      (fun x ↦ deriv (deriv u) x * q x * deriv q x * ψ x) (Ioo 0 L)) :
    IntegrableOn (fun x ↦ deriv q x * deriv (stationaryResidual 1 c c q u) x * ψ x)
      (Ioo 0 L) := by
  apply ((hd.transport_term.const_mul (-1 / 2 : ℝ)).add hcross).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simp only [Pi.add_apply]
  rw [deriv_stationaryResidual_equal_rates (hq x hx)
    (hd.derivative x hx).differentiableAt (hu x hx) (huX x hx)]
  unfold transportWeight transportProfile
  ring

/-- The derivative-transport domain identifies the residual pairing with
nonlinear derivative production. Only the cross pairing needs a separate domain. -/
theorem integral_deriv_stationaryResidual_eq
    {L c : ℝ} {q u ψ : ℝ → ℝ}
    (hL : 0 < L)
    (hq : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ q x)
    (hu : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ u x)
    (huX : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (deriv u) x)
    (hψ : ∀ x ∈ Ioo 0 L, 0 < ψ x)
    (hd : DerivativeTransportDomain L c u q ψ)
    (hcross : IntegrableOn
      (fun x ↦ deriv (deriv u) x * q x * deriv q x * ψ x) (Ioo 0 L)) :
    (∫ x in Ioo 0 L, deriv q x * deriv (stationaryResidual 1 c c q u) x * ψ x) =
      (∫ x in Ioo 0 L,
        derivativeDampingCoefficient c u (deriv u) ψ (deriv ψ) x * deriv q x ^ 2 * ψ x) +
      ∫ x in Ioo 0 L, deriv (deriv u) x * q x * deriv q x * ψ x := by
  have hT : IntegrableOn
      (dampingTransportIntegrand c u (deriv q) (deriv (deriv q)) ψ) (Ioo 0 L) := by
    apply (hd.transport_term.const_mul (-1 / 2 : ℝ)).congr
    filter_upwards with x
    simp only [dampingTransportIntegrand, transportWeight]
    ring
  have heq :
      (fun x ↦ deriv q x * deriv (stationaryResidual 1 c c q u) x * ψ x) =ᵐ[
        volume.restrict (Ioo 0 L)] fun x ↦
          dampingTransportIntegrand c u (deriv q) (deriv (deriv q)) ψ x +
            deriv (deriv u) x * q x * deriv q x * ψ x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [deriv_stationaryResidual_equal_rates (hq x hx)
      (hd.derivative x hx).differentiableAt (hu x hx) (huX x hx)]
    unfold dampingTransportIntegrand
    ring
  rw [integral_congr_ae heq, integral_add hT hcross]
  congr 1
  rw [integral_dampingTransportIntegrand_eq hL (fun x hx ↦ (hu x hx).hasDerivAt)
    hd.derivative hd.weight_derivative hd.derivative_term hd.transport_term
    hd.left_flux hd.right_flux]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  have hw := derivativeDampingCoefficient_mul_weight
    (cEll := c) (ubar := u) (ubarX := deriv u) (psiX := deriv ψ) (hψ x hx).ne'
  change (1 / 2 : ℝ) * transportWeightDerivative c u (deriv u) ψ (deriv ψ) x *
    deriv q x ^ 2 = _
  calc
    _ = (derivativeDampingCoefficient c u (deriv u) ψ (deriv ψ) x * ψ x) *
        deriv q x ^ 2 := by rw [hw]
    _ = _ := by ring

end DeGregorio.LinearStability
