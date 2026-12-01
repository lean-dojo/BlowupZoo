/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import DeGregorio.LinearStability.Weight
import CAS.ExactTactic

/-!
# Interaction decomposition for the Chen–Hou–Huang stability estimate

In the weighted linear energy estimate for the De Gregorio model, the interaction between the
perturbation `ω`, with velocity `u` and rates `c_ℓ`, `c_ω`, and the approximate self-similar
profile `ω̄` enters through the integral of `((u_x + c_ω) ω̄ - (c_ℓ x + u) ω̄_x) · ω φ` against
the singular weight `φ` on `(0, L)` (`interactionTerm`). Its integrand decomposes as in equations
(4.9) to (4.11) of the stability analysis of Chen, Hou and Huang. A partition of unity
`χ₀ + χ_L = 1` splits the integrand into an origin piece and a right-endpoint piece, and near each
endpoint the coefficient is rewritten (under the scaling relation `c_ℓ = c_ω`, and at the right
endpoint the normalization `u(L) = -c_ω L`) as the sum of

* an interior divided-difference term, at the origin a combination of `(u_x(x) - u_x(0)) / x²`
  and `(u(x) - u_x(0) x) / x³`, both bounded for a smooth odd velocity;
* a term proportional to the profile factor that also appears in the definition of the singular
  weight, so that this piece can be absorbed into the weighted energy;
* a one-dimensional boundary mode proportional to `(c_ω + u_x(0)) x ω̄_x`, carrying only the
  endpoint value of `u_x`.

The algebra is stated pointwise, before integration and with no use of `deriv`.

## Main results

* `interactionIntegrand_eq_localized_add`: the cutoff partition (4.9) of the interaction
  integrand.
* `localizedInteractionIntegrand_eq_origin_sum`: the pointwise form of equation (4.10), the origin
  decomposition into `I₁₁ + I₁₂ + I₁₃`.
* `localizedInteractionIntegrand_eq_right_sum`: the pointwise form of equation (4.11), the
  right-endpoint decomposition into `I₂₁ + I₂₂ + I₂₃`.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.2, equations (4.9) to (4.11).
-/

@[expose] public section

namespace DeGregorio.LinearStability

open MeasureTheory Set

noncomputable section

/-- Coefficient of the perturbation in the interaction term from equation (4.7). -/
def interactionCoefficient (cEll cOmega : ℝ)
    (u uX omegaBar omegaBarX : ℝ → ℝ) (x : ℝ) : ℝ :=
  (uX x + cOmega) * omegaBar x -
    (cEll * x + u x) * omegaBarX x

/-- Interaction integrand localized by a cutoff. -/
def localizedInteractionIntegrand (cEll cOmega : ℝ)
    (u uX omegaBar omegaBarX omega phi chi : ℝ → ℝ) (x : ℝ) : ℝ :=
  interactionCoefficient cEll cOmega u uX omegaBar omegaBarX x *
    (omega x * phi x * chi x)

/-- The full interaction term in equation (4.7). -/
def interactionTerm (L cEll cOmega : ℝ)
    (u uX omegaBar omegaBarX omega phi : ℝ → ℝ) : ℝ :=
  ∫ x in Ioo 0 L,
    interactionCoefficient cEll cOmega u uX omegaBar omegaBarX x *
      (omega x * phi x)

/-- Pointwise partition of the interaction integrand. -/
theorem interactionIntegrand_eq_localized_add
    {cEll cOmega x : ℝ}
    {u uX omegaBar omegaBarX omega phi chiOrigin chiRight : ℝ → ℝ}
    (hpartition : chiOrigin x + chiRight x = 1) :
    interactionCoefficient cEll cOmega u uX omegaBar omegaBarX x *
        (omega x * phi x) =
      localizedInteractionIntegrand cEll cOmega
          u uX omegaBar omegaBarX omega phi chiOrigin x +
        localizedInteractionIntegrand cEll cOmega
          u uX omegaBar omegaBarX omega phi chiRight x := by
  unfold localizedInteractionIntegrand
  rw [← mul_add, ← mul_add, hpartition, mul_one]

/-- Divided-difference coefficient in the origin contribution `I₁₁`. -/
def originInteriorCoefficient (u uX : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 5 : ℝ) * (uX x - uX 0) / x ^ 2 -
    (u x - uX 0 * x) / x ^ 3

/-- Integrand denoted by `I₁₁` in equation (4.10). -/
def originInteriorIntegrand
    (u uX omegaBarX omega phi chiOrigin : ℝ → ℝ) (x : ℝ) : ℝ :=
  originInteriorCoefficient u uX x * (x ^ 3 * omegaBarX x) *
    (omega x * phi x * chiOrigin x)

/-- Integrand denoted by `I₁₂` in equation (4.10). -/
def originProfileIntegrand (cOmega : ℝ)
    (uX omegaBar omegaBarX omega phi chiOrigin : ℝ → ℝ) (x : ℝ) : ℝ :=
  (cOmega + uX x) * originProfileFactor omegaBar omegaBarX x *
    (omega x * phi x * chiOrigin x)

/-- Integrand denoted by `I₁₃` in equation (4.10). -/
def originBoundaryIntegrand (cOmega : ℝ)
    (uX omegaBarX omega phi chiOrigin : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(4 / 5 : ℝ) * (cOmega + uX 0) * (x * omegaBarX x) *
    (omega x * phi x * chiOrigin x)

/-- Algebraic decomposition of the interaction coefficient near the origin. -/
private theorem interactionCoefficient_eq_origin_decomposition
    {cEll cOmega x : ℝ} {u uX omegaBar omegaBarX : ℝ → ℝ}
    (hscale : cEll = cOmega)
    (hx : x ≠ 0) :
    interactionCoefficient cEll cOmega u uX omegaBar omegaBarX x =
      originInteriorCoefficient u uX x * (x ^ 3 * omegaBarX x) +
        (cOmega + uX x) * originProfileFactor omegaBar omegaBarX x -
        (4 / 5 : ℝ) * (cOmega + uX 0) * (x * omegaBarX x) := by
  subst cEll
  unfold interactionCoefficient originInteriorCoefficient originProfileFactor
  cas

/-- Pointwise form of equation (4.10). -/
theorem localizedInteractionIntegrand_eq_origin_sum
    {cEll cOmega x : ℝ}
    {u uX omegaBar omegaBarX omega phi chiOrigin : ℝ → ℝ}
    (hscale : cEll = cOmega)
    (hx : x ≠ 0) :
    localizedInteractionIntegrand cEll cOmega
        u uX omegaBar omegaBarX omega phi chiOrigin x =
      originInteriorIntegrand u uX omegaBarX omega phi chiOrigin x +
        originProfileIntegrand cOmega
          uX omegaBar omegaBarX omega phi chiOrigin x +
        originBoundaryIntegrand cOmega
          uX omegaBarX omega phi chiOrigin x := by
  rw [localizedInteractionIntegrand, interactionCoefficient_eq_origin_decomposition hscale hx]
  unfold originInteriorIntegrand originProfileIntegrand originBoundaryIntegrand
  ring

/-- Divided-difference coefficient in the right-endpoint contribution `I₂₁`. -/
def rightInteriorCoefficient (L : ℝ) (u uX : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 3 : ℝ) * (uX x - uX L) / (x - L) -
    (u x - u L - uX L * (x - L)) / (x - L) ^ 2

/-- Integrand denoted by `I₂₁` in equation (4.11). -/
def rightInteriorIntegrand (L : ℝ)
    (u uX omegaBarX omega phi chiRight : ℝ → ℝ) (x : ℝ) : ℝ :=
  rightInteriorCoefficient L u uX x * ((x - L) ^ 2 * omegaBarX x) *
    (omega x * phi x * chiRight x)

/-- Integrand denoted by `I₂₂` in equation (4.11). -/
def rightProfileIntegrand (L cOmega : ℝ)
    (uX omegaBar omegaBarX omega phi chiRight : ℝ → ℝ) (x : ℝ) : ℝ :=
  (cOmega + uX x) * rightProfileFactor L omegaBar omegaBarX x *
    (omega x * phi x * chiRight x)

/-- Integrand denoted by `I₂₃` in equation (4.11). -/
def rightBoundaryIntegrand (L cOmega : ℝ)
    (uX omegaBarX omega phi chiRight : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(2 / 3 : ℝ) * (cOmega + uX L) * ((x - L) * omegaBarX x) *
    (omega x * phi x * chiRight x)

/-- Algebraic decomposition of the interaction coefficient near the right endpoint. -/
private theorem interactionCoefficient_eq_right_decomposition
    {L cEll cOmega x : ℝ} {u uX omegaBar omegaBarX : ℝ → ℝ}
    (hscale : cEll = cOmega)
    (hnormalization : u L + cOmega * L = 0)
    (hx : x ≠ L) :
    interactionCoefficient cEll cOmega u uX omegaBar omegaBarX x =
      rightInteriorCoefficient L u uX x * ((x - L) ^ 2 * omegaBarX x) +
        (cOmega + uX x) * rightProfileFactor L omegaBar omegaBarX x -
        (2 / 3 : ℝ) * (cOmega + uX L) * ((x - L) * omegaBarX x) := by
  subst cEll
  have huL : u L = -cOmega * L := by
    linarith
  unfold interactionCoefficient rightInteriorCoefficient rightProfileFactor
  rw [huL]
  cas

/-- Pointwise form of equation (4.11). -/
theorem localizedInteractionIntegrand_eq_right_sum
    {L cEll cOmega x : ℝ}
    {u uX omegaBar omegaBarX omega phi chiRight : ℝ → ℝ}
    (hscale : cEll = cOmega)
    (hnormalization : u L + cOmega * L = 0)
    (hx : x ≠ L) :
    localizedInteractionIntegrand cEll cOmega
        u uX omegaBar omegaBarX omega phi chiRight x =
      rightInteriorIntegrand L u uX omegaBarX omega phi chiRight x +
        rightProfileIntegrand L cOmega
          uX omegaBar omegaBarX omega phi chiRight x +
        rightBoundaryIntegrand L cOmega
          uX omegaBarX omega phi chiRight x := by
  rw [localizedInteractionIntegrand,
    interactionCoefficient_eq_right_decomposition hscale hnormalization hx]
  unfold rightInteriorIntegrand rightProfileIntegrand rightBoundaryIntegrand
  ring

end

end DeGregorio.LinearStability
