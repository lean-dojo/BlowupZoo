/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Coefficients.Path.Smooth
import Euler.Analysis.Sobolev.Words.OperatorCoordinates

/-!
# Coefficient paths on cylinder Sobolev spaces

Multiplication by the coefficient `smoothCoefficient P A hA t` is a bounded operator
`sobolevOperator P A hA q t` on the order-`q` cylinder Sobolev space, built from the height-`q`
coefficient jet. Its value is the `L²` operator applied to the value, and its derivatives obey the
Leibniz rule with the derivative path `orbitDerivativePath A eᵢ`. Induction on `q` through this rule
shows the operator depends continuously on `t` in operator norm.

## Implementation notes

The `private local instance` declarations speed up instance search for the bounded-function
spaces.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.1 and 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.CoefficientPath

open Set MeasureTheory ContinuousLinearMap Euler.MeanCoefficients Euler.SpatialSobolevInverse
  Euler.CylinderSobolev Euler.CylinderSobolevSpace Euler.SobolevCoefficientPressure

open scoped ContDiff BoundedContinuousFunction

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

private local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedAddCommGroup (ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) := inferInstance

variable (P : ℝ) [Fact (0 < P)]
  (A : C(K, ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3))
  (hA : ContDiff ℝ ∞ (translateCoefficientPath A))

/-- Multiplication by `smoothCoefficient P A hA t` as a bounded operator on `SobolevSpace P q`. -/
@[expose] def sobolevOperator (q : ℕ) (t : K) : SobolevSpace P q →L[ℝ] SobolevSpace P q :=
  coefficientSobolevOperator P (coefficientJet P A hA q t)

/-- The value of `sobolevOperator … u` is the `L²` coefficient operator applied to the value of
`u`. -/
@[simp] private theorem sobolevOperator_value (q : ℕ) (t : K) (u : SobolevSpace P q) :
    value P (sobolevOperator P A hA q t u) =
      (smoothCoefficient P A hA t).operator (value P u) :=
  coefficientSobolevOperator_value P (coefficientJet P A hA q t) u

/-- Operator form of `sobolevOperator_value`. -/
private theorem sobolevOperator_value_comp (q : ℕ) (t : K) :
    (valueOperator P q).comp (sobolevOperator P A hA q t) =
      (smoothCoefficient P A hA t).operator.comp (valueOperator P q) := by
  apply ContinuousLinearMap.ext
  intro u
  exact sobolevOperator_value P A hA q t u

/-- Leibniz rule: `∂ᵢ(A u) = A ∂ᵢu + (∂ᵢA) u`, where `∂ᵢA` is the coefficient path
`orbitDerivativePath A eᵢ` and `u` is truncated to order `q`. -/
private theorem sobolevOperator_derivative (q : ℕ) (t : K) (i : Fin 4)
    (u : SobolevSpace P (q + 1)) :
    derivativeOperator P q i (sobolevOperator P A hA (q+1) t u) =
      sobolevOperator P A hA q t (derivativeOperator P q i u) +
      sobolevOperator P (orbitDerivativePath A (standardDirection i).1)
        (orbitDerivativePath_orbit A hA (standardDirection i).1) q t (truncateOperator P q u) := by
  apply value_injective P
  have h₁ := derivativeOperator_hasDerivAt P i (sobolevOperator P A hA (q+1) t u)
  rw [sobolevOperator_value] at h₁
  have h₂ := (smoothCoefficient P A hA t).product_hasDerivAt
    (smoothCoefficient P (orbitDerivativePath A (standardDirection i).1)
      (orbitDerivativePath_orbit A hA (standardDirection i).1) t)
    (standardDirection i)
        (fun x ↦ (cylinder_fieldDerivative P A hA t (standardDirection i) x).symm)
    (value P u) (value P (derivativeOperator P q i u)) (derivativeOperator_hasDerivAt P i u)
  change value P (derivativeOperator P q i (sobolevOperator P A hA (q+1) t u)) =
    value P (sobolevOperator P A hA q t (derivativeOperator P q i u)) +
    value P (sobolevOperator P (orbitDerivativePath A (standardDirection i).1)
      (orbitDerivativePath_orbit A hA (standardDirection i).1) q t (truncateOperator P q u))
  simp only [sobolevOperator_value,value_truncateOperator]
  exact h₁.unique h₂

/-- Operator form of `sobolevOperator_derivative`. -/
private theorem sobolevOperator_derivative_comp (q : ℕ) (t : K) (i : Fin 4) :
    (derivativeOperator P q i).comp (sobolevOperator P A hA (q+1) t) =
      (sobolevOperator P A hA q t).comp (derivativeOperator P q i) +
      (sobolevOperator P (orbitDerivativePath A (standardDirection i).1)
        (orbitDerivativePath_orbit A hA (standardDirection i).1) q t).comp (truncateOperator P q) :=
          by
  apply ContinuousLinearMap.ext
  intro u
  exact sobolevOperator_derivative P A hA q t i u

/-- The Sobolev multiplication operator of a coefficient path depends continuously on `t` at
every finite order. -/
theorem sobolevOperator_continuous (q : ℕ) :
    Continuous (fun t ↦ sobolevOperator P A hA q t) := by
  induction q generalizing A with
  | zero =>
    apply continuous_of_valueComposition P
    simp_rw [sobolevOperator_value_comp]
    exact (smoothCoefficient_operator_continuous P A hA).clm_comp_const (valueOperator P 0)
  | succ q ih =>
    apply continuous_of_value_and_derivatives P q
    · simp_rw [sobolevOperator_value_comp]
      exact (smoothCoefficient_operator_continuous P A hA).clm_comp_const (valueOperator P (q+1))
    · intro i
      simp_rw [sobolevOperator_derivative_comp]
      exact ((ih A hA).clm_comp_const (derivativeOperator P q i)).add
        ((ih (orbitDerivativePath A (standardDirection i).1)
          (orbitDerivativePath_orbit A hA (standardDirection i).1)).clm_comp_const
              (truncateOperator P q))

end Euler.CoefficientPath
