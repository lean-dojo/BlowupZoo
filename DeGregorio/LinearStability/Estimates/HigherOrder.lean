/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.LinearStability.Estimates.WeightedBounds
import CAS.ExactTactic

/-!
# The profile's weighted derivative energy

The weight `ψ = -(1/x - x/L²)/ω̄` and the coefficient `D₂` are those of equations (4.37) and
(4.39) of Chen, Hou and Huang. The weight is positive
where the profile is negative, and `D₂ ψ` is half the derivative of the transport
weight. The Hilbert cancellation in (4.41) is proved in
`PDE.Analysis.Fourier.HilbertTransform.DerivativeCancellation`.

## Main definitions

* `derivativeEnergyWeight`: the weight `ψ` of (4.37).
* `derivativeDampingCoefficient`: the coefficient `D₂` of (4.39).
* `derivativeLinearProduction`: the derivative linear production after (4.41).

## Main results

* `derivativeEnergyWeight_pos`: `ψ` is positive where the profile is negative.
* `derivative_cross_young`: the Young split in (4.44).

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.4, equations (4.37) to (4.44).
-/

@[expose] public section

namespace DeGregorio.LinearStability

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

/-- The derivative-energy weight in equation (4.37). -/
def derivativeEnergyWeight (L : ℝ) (omegaBar : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(omegaBar x)⁻¹ * (1 / x - x / L ^ 2)

/-- The derivative weight is positive wherever the profile is negative inside its support. -/
theorem derivativeEnergyWeight_pos
    {L x : ℝ} {omegaBar : ℝ → ℝ}
    (hx : x ∈ Ioo 0 L) (hprofile : omegaBar x < 0) :
    0 < derivativeEnergyWeight L omegaBar x := by
  have hL : 0 < L := hx.1.trans hx.2
  have hLne : L ≠ 0 := ne_of_gt hL
  have hxne : x ≠ 0 := ne_of_gt hx.1
  have hfactor : 1 / x - x / L ^ 2 = (L - x) * (L + x) / (x * L ^ 2) := by
    cas
  have hkernel : 0 < 1 / x - x / L ^ 2 := by
    rw [hfactor]
    exact div_pos (mul_pos (sub_pos.mpr hx.2) (add_pos hL hx.1))
      (mul_pos hx.1 (sq_pos_of_pos hL))
  exact mul_pos (neg_pos.mpr (inv_neg_iff.mpr hprofile)) hkernel

/-- A negative profile on `(0, L)` makes `ψ` nonnegative there. -/
theorem derivativeEnergyWeight_nonneg {L : ℝ} {omegaBar : ℝ → ℝ}
    (hprofile : ∀ x ∈ Ioo 0 L, omegaBar x < 0) :
    ∀ x ∈ Ioo 0 L, 0 ≤ derivativeEnergyWeight L omegaBar x :=
  fun x hx ↦ (derivativeEnergyWeight_pos hx (hprofile x hx)).le

/-- The coefficient `D₂` in (4.39); the stretching terms cancel when `c̄ω = c̄l`. -/
def derivativeDampingCoefficient
    (cEll : ℝ) (ubar ubarX psi psiX : ℝ → ℝ) (x : ℝ) : ℝ :=
  transportWeightDerivative cEll ubar ubarX psi psiX x / (2 * psi x)

/-- Multiplication by `ψ` recovers the derivative damping density. -/
theorem derivativeDampingCoefficient_mul_weight
    {cEll x : ℝ} {ubar ubarX psi psiX : ℝ → ℝ} (hpsi : psi x ≠ 0) :
    derivativeDampingCoefficient cEll ubar ubarX psi psiX x * psi x =
      (1 / 2 : ℝ) * transportWeightDerivative cEll ubar ubarX psi psiX x := by
  unfold derivativeDampingCoefficient
  field_simp

/-- The Young split in (4.44), with no loss beyond `ε E₁ + C₁² E₀/(4ε)`. -/
theorem derivative_cross_young
    {E₀ E₁ C₁ ε : ℝ} (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁) (hε : 0 < ε) :
    C₁ * √E₀ * √E₁ ≤ ε * E₁ + (4 * ε)⁻¹ * C₁ ^ 2 * E₀ := by
  have hyoung := two_mul_le_add_mul_sq (a := √E₁) (b := C₁ * √E₀)
    (mul_pos (by positivity : (0 : ℝ) < 2) hε)
  rw [Real.sq_sqrt hE₁, mul_pow, Real.sq_sqrt hE₀] at hyoung
  have hεne : ε ≠ 0 := ne_of_gt hε
  have hscale : (2 * ε)⁻¹ = 2 * (4 * ε)⁻¹ := by cas using hεne
  rw [hscale] at hyoung
  nlinarith [hyoung]

/-- The derivative linear production after the Hilbert cancellation (4.41).

Its three terms are respectively derivative transport, `ūxx ω`, and
`-(c x + u) ω̄xx`. Identifying this with the full linearized derivative pairing
requires the cancellation of the omitted `uxx ω̄` pairing. -/
def derivativeLinearProduction (L cBar c : ℝ)
    (ubar ubarXX u omegaBarXX omega omegaX omegaXX psi : ℝ → ℝ) : ℝ :=
  (∫ x in Ioo 0 L, dampingTransportIntegrand cBar ubar omegaX omegaXX psi x) +
    (∫ x in Ioo 0 L, omega x * omegaX x * (ubarXX x * psi x)) -
    ∫ x in Ioo 0 L, transportProfile c u x * omegaX x * (omegaBarXX x * psi x)

end

end DeGregorio.LinearStability
