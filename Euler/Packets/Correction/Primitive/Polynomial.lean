/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Coefficients.CostMonotone
public import Euler.Packets.Correction.Coefficient.Budget

/-!
# Polynomial envelopes for the correction constants

Every primitive coefficient constant of the packet correction is majorized by a fixed polynomial in
one bound `X`. Each envelope is defined as a real function and as a polynomial, and the two agree
on evaluation. The pressure inverse uses the fixed-order recursion at orders five and six.

## Main definitions

* `primitiveEnvelope`: the sum of the metric, linear, quadratic, radius, pressure, multiplier and
  term envelopes at `X`.
* `primitivePolynomial`: the same sum as a polynomial in `X`.

## Main results

* `primitivePolynomial_eval`: evaluating `primitivePolynomial` at `X` gives `primitiveEnvelope`.
* `primitive_components`: for `0 ≤ X`, `primitiveEnvelope` dominates each of its summands.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.PacketCorrectionPrimitive

open Euler.ParameterWordGevrey Euler.CoefficientJetPressureBounds Euler.PacketCorrectionCoefficients
  Euler.CylinderPathProduct

/-- The metric envelope at `X`. -/
@[expose] def metricEnvelope (X : ℝ) : ℝ := correctionMetricEnvelope X X
/-- The linear envelope at `X`. -/
@[expose] def linearEnvelope (X : ℝ) : ℝ := correctionLinearEnvelope X X X
/-- The quadratic envelope at `X`. -/
@[expose] def quadraticEnvelope (X : ℝ) : ℝ := correctionQuadraticEnvelope X X X
/-- The radius envelope at `X`. -/
@[expose] def radiusEnvelope (X : ℝ) : ℝ := 1+(1+metricEnvelope X)*(64*X)+64*X
/-- The pressure envelope at `X`. -/
@[expose] def pressureEnvelope (X : ℝ) : ℝ :=
  1+pressureCost ((1+X)^2)⁻¹ (metricEnvelope X) 5+
    pressureCost ((1+X)^2)⁻¹ (metricEnvelope X) 6
/-- The multiplier envelope at `X`. -/
@[expose] def multiplierEnvelope (X : ℝ) : ℝ := 3*sobolevCoefficientAmplitude (Fin 4) 6 X X
/-- The term envelope at `X`. -/
@[expose] def termEnvelope (P : ℝ) [Fact (0 < P)] (X : ℝ) : ℝ :=
  2*(1+multiplierEnvelope X+9*productBlockConstant P*multiplierEnvelope X)
/-- The sum of all primitive envelopes at `X`. -/
def primitiveEnvelope (P : ℝ) [Fact (0 < P)] (X : ℝ) : ℝ :=
  1+(1+X)+X^2+3*X*X*X+2*X*X+metricEnvelope X+linearEnvelope X+
    quadraticEnvelope X+radiusEnvelope X+pressureEnvelope X+
    multiplierEnvelope X+termEnvelope P X

/-- The metric envelope as a polynomial. -/
@[expose] def metricPolynomial : Polynomial ℝ :=
  coefficientPolynomial 6 (4*Polynomial.X) (3*Polynomial.X*Polynomial.X)
/-- The linear envelope as a polynomial. -/
@[expose] def linearPolynomial : Polynomial ℝ :=
  2*coefficientPolynomial 6 (4*Polynomial.X) (6*Polynomial.X*Polynomial.X)
/-- The quadratic envelope as a polynomial. -/
@[expose] def quadraticPolynomial : Polynomial ℝ :=
  6*coefficientPolynomial 6 (4*Polynomial.X) (3*Polynomial.X*(Polynomial.X*Polynomial.X))
/-- The radius envelope as a polynomial. -/
@[expose] def radiusPolynomial : Polynomial ℝ :=
  1+(1+metricPolynomial)*(64*Polynomial.X)+64*Polynomial.X
/-- The pressure envelope as a polynomial. -/
@[expose] def pressurePolynomialEnvelope : Polynomial ℝ :=
  1+pressurePolynomial ((1+Polynomial.X)^2) metricPolynomial 5+
    pressurePolynomial ((1+Polynomial.X)^2) metricPolynomial 6
/-- The multiplier envelope as a polynomial. -/
@[expose] def multiplierPolynomial : Polynomial ℝ :=
  3*coefficientPolynomial 6 Polynomial.X Polynomial.X
/-- The term envelope as a polynomial. -/
@[expose] def termPolynomial (P : ℝ) [Fact (0 < P)] : Polynomial ℝ :=
  2*(1+multiplierPolynomial+9*Polynomial.C (productBlockConstant P)*multiplierPolynomial)
/-- The primitive envelope as a polynomial. -/
@[expose] def primitivePolynomial (P : ℝ) [Fact (0 < P)] : Polynomial ℝ :=
  let X : Polynomial ℝ := Polynomial.X
  1+(1+X)+X^2+3*X*X*X+2*X*X+metricPolynomial+linearPolynomial+
    quadraticPolynomial+radiusPolynomial+pressurePolynomialEnvelope+
    multiplierPolynomial+termPolynomial P

/-- Evaluating the metric polynomial gives the metric envelope. -/
private theorem metricPolynomial_eval (X : ℝ) : metricPolynomial.eval X=metricEnvelope X := by
  simp only [metricPolynomial, coefficientPolynomial_eval, metricEnvelope, correctionMetricEnvelope,
    Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]

/-- Evaluating the linear polynomial gives the linear envelope. -/
private theorem linearPolynomial_eval (X : ℝ) : linearPolynomial.eval X=linearEnvelope X := by
  simp only [linearPolynomial, coefficientPolynomial_eval, linearEnvelope, correctionLinearEnvelope,
    Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]

/-- Evaluating the quadratic polynomial gives the quadratic envelope. -/
private theorem quadraticPolynomial_eval (X : ℝ) :
    quadraticPolynomial.eval X=quadraticEnvelope X := by
  simp only [quadraticPolynomial, coefficientPolynomial_eval, quadraticEnvelope,
      correctionQuadraticEnvelope,
    Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]

/-- Evaluating the radius polynomial gives the radius envelope. -/
theorem radiusPolynomial_eval (X : ℝ) : radiusPolynomial.eval X=radiusEnvelope X := by
  simp only [radiusPolynomial, radiusEnvelope, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_X, metricPolynomial_eval]

/-- Evaluating the pressure polynomial gives the pressure envelope. -/
private theorem pressurePolynomialEnvelope_eval (X : ℝ) :
    pressurePolynomialEnvelope.eval X=pressureEnvelope X := by
  simp only [pressurePolynomialEnvelope, pressureEnvelope, pressurePolynomial_eval,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
    metricPolynomial_eval]

/-- Evaluating the multiplier polynomial gives the multiplier envelope. -/
private theorem multiplierPolynomial_eval (X : ℝ) :
    multiplierPolynomial.eval X=multiplierEnvelope X := by
  simp only [multiplierPolynomial, multiplierEnvelope, Polynomial.eval_mul, Polynomial.eval_ofNat,
    coefficientPolynomial_eval, Polynomial.eval_X]

/-- Evaluating the term polynomial gives the term envelope. -/
private theorem termPolynomial_eval (P : ℝ) [Fact (0 < P)] (X : ℝ) :
    (termPolynomial P).eval X=termEnvelope P X := by
  simp only [termPolynomial, termEnvelope, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_C, multiplierPolynomial_eval]

/-- Evaluating the primitive polynomial gives the primitive envelope. -/
theorem primitivePolynomial_eval (P : ℝ) [Fact (0 < P)] (X : ℝ) :
    (primitivePolynomial P).eval X=primitiveEnvelope P X := by
  simp only [primitivePolynomial, primitiveEnvelope, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X,
    metricPolynomial_eval, linearPolynomial_eval, quadraticPolynomial_eval, radiusPolynomial_eval,
    pressurePolynomialEnvelope_eval, multiplierPolynomial_eval, termPolynomial_eval]

/-- The primitive envelope dominates each of its components. -/
theorem primitive_components (P X : ℝ) [Fact (0 < P)] (hX : 0 ≤ X) :
    1 ≤ primitiveEnvelope P X ∧ 1+X ≤ primitiveEnvelope P X ∧
    X^2 ≤ primitiveEnvelope P X ∧ 3*X*X*X ≤ primitiveEnvelope P X ∧
    2*X*X ≤ primitiveEnvelope P X ∧ metricEnvelope X ≤ primitiveEnvelope P X ∧
    linearEnvelope X ≤ primitiveEnvelope P X ∧ quadraticEnvelope X ≤ primitiveEnvelope P X ∧
    radiusEnvelope X ≤ primitiveEnvelope P X ∧ pressureEnvelope X ≤ primitiveEnvelope P X ∧
    multiplierEnvelope X ≤ primitiveEnvelope P X ∧ termEnvelope P X ≤ primitiveEnvelope P X := by
  have hm : 0 ≤ metricEnvelope X :=
    sobolevCoefficientAmplitude_nonneg 6 (4*X) (3*X*X) (by positivity) (by positivity)
  have hl : 0 ≤ linearEnvelope X := mul_nonneg (by norm_num)
    (sobolevCoefficientAmplitude_nonneg 6 (4*X) (6*X*X) (by positivity) (by positivity))
  have hq : 0 ≤ quadraticEnvelope X := mul_nonneg (by norm_num)
    (sobolevCoefficientAmplitude_nonneg 6 (4*X) (3*X*(X*X)) (by positivity) (by positivity))
  have hr : 0 ≤ radiusEnvelope X := by unfold radiusEnvelope; positivity
  have h5 := pressureCost_nonneg ((1+X)^2)⁻¹ (metricEnvelope X) (by positivity) hm 5
  have h6 := pressureCost_nonneg ((1+X)^2)⁻¹ (metricEnvelope X) (by positivity) hm 6
  have hp : 0 ≤ pressureEnvelope X := by unfold pressureEnvelope; positivity
  have hb : 0 ≤ multiplierEnvelope X := mul_nonneg (by norm_num)
    (sobolevCoefficientAmplitude_nonneg 6 X X hX hX)
  have ht : 0 ≤ termEnvelope P X := by
    have hc := productBlockConstant_nonneg P
    unfold termEnvelope
    positivity
  have h2 : 0 ≤ X^2 := sq_nonneg X
  have h3 : 0 ≤ 3*X*X*X := by positivity
  unfold primitiveEnvelope
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end Euler.PacketCorrectionPrimitive
