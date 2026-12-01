/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.LinearStability.Estimates.HigherOrder
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The nonlinear weighted energy production

`nonlinearEnergyProduction` is the nonlinear production `N₁ + μ N₂` of Section 4.4.1 of Chen,
Hou and Huang in the form after integration by parts that precedes their estimate (4.46), with
the perturbation scaling `cω = cl = c`. Its identification with the time
derivative of an evolution energy requires the evolution and boundary hypotheses.

The weighted transport coefficients are bounded from the differentiated-weight
inequalities and `|c|, |ux| ≤ U`. The transport profile is bounded by the mean value
theorem from both endpoints.

## Main definitions

* `nonlinearEnergyProduction`: the two nonlinear pairings after integration by parts.
* `nonlinearTransportConstant`: the transport constant `2(1+B)`.

## Main results

* `transportProfile_abs_le_min`: `|c x + u| ≤ 2 min(x, L-x) U`.
* `nonlinear_dampingCoefficient_le`: the damping coefficient is at most `(C₂ + 2) U`.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.4.1, the estimate of `N₁ + μ N₂` leading to (4.46).
-/

@[expose] public section

namespace DeGregorio.LinearStability

open MeasureTheory Set

noncomputable section

/-- The endpoint normalization and velocity bound give the transport estimate in §4.4.1.

The mean value theorem is applied from both endpoints. Regularity on the closed interval
is imposed on `u`, not on either singular energy weight. -/
theorem transportProfile_abs_le_min
    {L c U x : ℝ} {u uX : ℝ → ℝ}
    (hx : x ∈ Icc 0 L) (hc : |c| ≤ U)
    (hu : ∀ y ∈ Icc 0 L, HasDerivWithinAt u (uX y) (Icc 0 L) y)
    (huX : ∀ y ∈ Icc 0 L, |uX y| ≤ U)
    (hleft : transportProfile c u 0 = 0)
    (hright : transportProfile c u L = 0) :
    |transportProfile c u x| ≤ 2 * min x (L - x) * U := by
  have hL : 0 ≤ L := hx.1.trans hx.2
  have hderiv : ∀ y ∈ Icc 0 L,
      HasDerivWithinAt (transportProfile c u) (c + uX y) (Icc 0 L) y := by
    intro y hy
    change HasDerivWithinAt ((fun z : ℝ ↦ c * z) + u) (c + uX y) (Icc 0 L) y
    exact (hasDerivAt_const_mul (x := y) c).hasDerivWithinAt.add (hu y hy)
  have hbound : ∀ y ∈ Icc 0 L, ‖c + uX y‖ ≤ 2 * U := by
    intro y hy
    simpa only [Real.norm_eq_abs, two_mul] using
      (abs_add_le c (uX y)).trans (add_le_add hc (huX y hy))
  have h₀ := (convex_Icc (0 : ℝ) L).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (left_mem_Icc.mpr hL) hx
  have hL' := (convex_Icc (0 : ℝ) L).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (right_mem_Icc.mpr hL) hx
  simp only [hleft, sub_zero, Real.norm_eq_abs, abs_of_nonneg hx.1] at h₀
  simp only [hright, sub_zero, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hx.2),
    neg_sub] at hL'
  rcases le_total x (L - x) with h | h
  · rw [min_eq_left h]
    nlinarith [h₀]
  · rw [min_eq_right h]
    nlinarith [hL']

/-- The transport bound obtained from `|c|, |uX| ≤ U` and logarithmic weight bound `B`.
It is `2(1+B)`. -/
def nonlinearTransportConstant (B : ℝ) : ℝ :=
  2 * (1 + B)

/-- A logarithmic weight certificate bounds each nonlinear transport density.

For either `w = ϕ` or `w = ψ`, `hweight` follows by discarding the other nonnegative
summand in the bound for
`min(x,L-x) (|ϕx|/ϕ + |ψx|/ψ)` used to define `C₂` in §4.4.1.
The transport bound is `transportProfile_abs_le_min`. -/
theorem transportWeightDerivative_le_of_weight_bound
    {L c B U x : ℝ} {u uX w wX : ℝ → ℝ}
    (hU : 0 ≤ U) (hw : 0 ≤ w x)
    (hc : |c| ≤ U) (huX : |uX x| ≤ U)
    (htransport : |transportProfile c u x| ≤ 2 * min x (L - x) * U)
    (hweight : min x (L - x) * |wX x| ≤ B * w x) :
    transportWeightDerivative c u uX w wX x ≤
      nonlinearTransportConstant B * U * w x := by
  have hstretch : (c + uX x) * w x ≤ (2 * U) * w x := by
    apply mul_le_mul_of_nonneg_right _ hw
    linarith [le_abs_self c, le_abs_self (uX x)]
  have hprod : transportProfile c u x * wX x ≤ 2 * U * (B * w x) := by
    calc
      _ ≤ |transportProfile c u x| * |wX x| := by
        rw [← abs_mul]
        exact le_abs_self _
      _ ≤ (2 * min x (L - x) * U) * |wX x| :=
        mul_le_mul_of_nonneg_right htransport (abs_nonneg _)
      _ = (2 * U) * (min x (L - x) * |wX x|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hweight (by positivity)
  unfold transportWeightDerivative nonlinearTransportConstant
  nlinarith [mul_nonneg hU hw]

/-- The derivative transport coefficient is bounded by its differentiated-weight bound. -/
private theorem nonlinear_derivativeDampingCoefficient_le
    {c C₂ U x : ℝ} {u uX psi psiX : ℝ → ℝ}
    (hC₂ : 0 ≤ C₂) (hU : 0 ≤ U) (hpsi : 0 < psi x)
    (htransport :
      transportWeightDerivative c u uX psi psiX x ≤ C₂ * U * psi x) :
    derivativeDampingCoefficient c u uX psi psiX x ≤ C₂ * U := by
  unfold derivativeDampingCoefficient
  apply (div_le_iff₀ (mul_pos (by positivity : (0 : ℝ) < 2) hpsi)).2
  nlinarith [mul_nonneg (mul_nonneg hC₂ hU) hpsi.le]

/-- The stretching part costs at most `2 U`, in addition to the transport coefficient. -/
theorem nonlinear_dampingCoefficient_le
    {c C₂ U x : ℝ} {u uX phi phiX : ℝ → ℝ}
    (hC₂ : 0 ≤ C₂) (hphi : 0 < phi x)
    (hc : |c| ≤ U) (huX : |uX x| ≤ U)
    (htransport :
      transportWeightDerivative c u uX phi phiX x ≤ C₂ * U * phi x) :
    dampingCoefficient c c u uX phi phiX x ≤ (C₂ + 2) * U := by
  have hU : 0 ≤ U := (abs_nonneg c).trans hc
  have hD := nonlinear_derivativeDampingCoefficient_le hC₂ hU hphi htransport
  unfold dampingCoefficient derivativeDampingCoefficient at *
  linarith [le_abs_self c, le_abs_self (uX x)]

/-- The two nonlinear pairings after the IBP step preceding (4.46). -/
def nonlinearEnergyProduction (L μ c : ℝ)
    (u uX uXX omega omegaX phi phiX psi psiX : ℝ → ℝ) : ℝ :=
  (∫ x in Ioo 0 L, dampingCoefficient c c u uX phi phiX x * omega x ^ 2 * phi x) +
    μ * ((∫ x in Ioo 0 L,
      derivativeDampingCoefficient c u uX psi psiX x * omegaX x ^ 2 * psi x) +
      ∫ x in Ioo 0 L, uXX x * omega x * omegaX x * psi x)

end

end DeGregorio.LinearStability
