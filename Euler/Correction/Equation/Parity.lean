/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Sobolev.Compatibility.ParityOperators
public import Euler.Correction.Equation.Evolution.Euler
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Odd symmetry of the correction equation

Signed reflection `u ↦ -u(-x)` commutes with Sobolev restriction and with multiplication by an even
coefficient, and the pressure inverse commutes with it for an even metric. With an even linear
coefficient and odd quadratic coefficients, the raw source, the correction pressure and the
projected nonlinear source are all equivariant, so the correction equation preserves odd fields.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.CorrectionParity

open MeasureTheory InnerProductSpace Euler.SpatialSobolevInverse Euler.CylinderSobolev
  Euler.CylinderSobolevSpace Euler.SobolevCoefficientPressure Euler.SobolevTransport
  Euler.CorrectionOperators Euler.CylinderReflection Euler.SobolevReflection
  Euler.SobolevParityOperators

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Exact equivariance of the residual plus the linearized quadratic increment. -/
private theorem linearized_source_equivariant (R : X →L[ℝ] X) (S : Y →L[ℝ] Y)
    (B : X →L[ℝ] X →L[ℝ] Y) (C : X →L[ℝ] Y) (z : X) (r : Y)
    (hB : ∀ u v, S (B u v) = B (R u) (R v)) (hC : ∀ u, S (C u) = C (R u))
    (hz : R z = z) (hr : S r = r) (e : X) :
    S (r + linearize B C z e + B e e) = r + linearize B C z (R e) + B (R e) (R e) := by cas

variable (period : ℝ) [Fact (0 < period)]

/-- Signed reflection on Sobolev fields has the signed L² value. -/
theorem value_oddReflection {q : ℕ} (u : SobolevSpace period q) :
    value period (oddReflection period q u) = -reflection period (value period u) := by
  change -value period (sobolevReflection period q u) = _
  rw [value_sobolevReflection]

/-- Signed reflection commutes with restriction to the next Sobolev order. -/
private theorem truncate_oddReflection {q : ℕ} (u : SobolevSpace period (q + 1)) :
    truncateOperator period q (oddReflection period (q+1) u) =
      oddReflection period q (truncateOperator period q u) := by rfl

/-- An even coefficient commutes with signed reflection. -/
private theorem coefficient_oddReflection {q : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection q A)
    (hA : ∀ x, A.coefficient (-x) = A.coefficient x) (u : SobolevSpace period q) :
    oddReflection period q (coefficientSobolevOperator period K u) =
      coefficientSobolevOperator period K (oddReflection period q u) := by
  simp only [oddReflection_apply, map_neg]
  exact congrArg Neg.neg (coefficient_reflection period K hA u)

/-- The pressure-corrected source commutes with signed reflection. -/
private theorem projectedSource_oddReflection {q : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection q A)
    (hA : ∀ x, A.coefficient (-x) = A.coefficient x)
    (κ : ℝ) (m : ℝ^3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ) (u : SobolevSpace period q) :
    oddReflection period q (projectedSourceOperator period K κ m c hc hpos u) =
      projectedSourceOperator period K κ m c hc hpos (oddReflection period q u) := by
  simp only [oddReflection_apply, map_neg]
  exact congrArg Neg.neg (projectedSource_reflection period K hA κ m c hc hpos u)

/-- The non-pressure correction source has odd-reflection symmetry
under the source's even linear and odd quadratic coefficients. -/
private theorem rawSource_oddReflection {q : ℕ} (hq : 6 ≤ q) {T : Type*} [TopologicalSpace T]
    (D : CorrectionData period q T) (t : T)
    (hL : ∀ x, (D.linear.coefficient t).coefficient (-x) = (D.linear.coefficient t).coefficient x)
    (hQ : ∀ i x, ((D.quadratic i).coefficient t).coefficient (-x) =
      -((D.quadratic i).coefficient t).coefficient x)
    (hz : oddReflection period (q + 1) (D.approximation t) = D.approximation t)
    (hr : oddReflection period q (D.residual t) = D.residual t)
    (e : SobolevSpace period (q + 1)) :
    oddReflection period q (D.rawSource period hq t e) =
      D.rawSource period hq t (oddReflection period (q+1) e) := by
  let L := velocityComponents D.κ D.direction
  let hLnorm := velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound
  let F :=
      eulerBilinear period hq L hLnorm
      (fun i ↦ coefficientSobolevOperator period ((D.quadratic i).jet t))
  let C := (coefficientSobolevOperator period (D.linear.jet t)).comp (truncateOperator period q)
  have hF (u v : SobolevSpace period (q+1)) : oddReflection period q (F u v) =
      F (oddReflection period (q+1) u) (oddReflection period (q+1) v) :=
    eulerBilinear_oddReflection period hq L hLnorm (fun i ↦ (D.quadratic i).coefficient t)
      (fun i ↦ (D.quadratic i).jet t) hQ u v
  have hC (u : SobolevSpace period (q + 1)) : oddReflection period q (C u) =
      C (oddReflection period (q + 1) u) :=
    (coefficient_oddReflection period (D.linear.jet t) hL (truncateOperator period q u)).trans
      (congrArg (coefficientSobolevOperator period (D.linear.jet t))
            (truncate_oddReflection period u).symm)
  exact linearized_source_equivariant (oddReflection period (q+1)) (oddReflection period q) F C
    (D.approximation t) (D.residual t) hF hC hz hr e

/-- The projected nonlinear correction equation has the required
odd symmetry, derived from the concrete parity of its prescribed fields. -/
theorem correction_source_oddReflection {q : ℕ} (hq : 6 ≤ q) {T : Type*} [TopologicalSpace T]
    (D : CorrectionData period q T) (t : T)
    (hG : ∀ x, (D.metric.coefficient t).coefficient (-x) = (D.metric.coefficient t).coefficient x)
    (hL : ∀ x, (D.linear.coefficient t).coefficient (-x) = (D.linear.coefficient t).coefficient x)
    (hQ : ∀ i x, ((D.quadratic i).coefficient t).coefficient (-x) =
      -((D.quadratic i).coefficient t).coefficient x)
    (hz : oddReflection period (q + 1) (D.approximation t) = D.approximation t)
    (hr : oddReflection period q (D.residual t) = D.residual t)
    (e : SobolevSpace period (q + 1)) :
    oddReflection period q ((D.coefficients period hq).apply t e) =
      (D.coefficients period hq).apply t (oddReflection period (q+1) e) := by
  change oddReflection period q (-(projectedSourceOperator period (D.metric.jet t) D.κ D.direction
    D.coercivity D.coercivity_pos (D.metric_pos t) (D.rawSource period hq t e))) = _
  rw [map_neg]
  exact congrArg Neg.neg ((projectedSource_oddReflection period (D.metric.jet t) hG D.κ D.direction
    D.coercivity D.coercivity_pos (D.metric_pos t) (D.rawSource period hq t e)).trans
    (congrArg
          (projectedSourceOperator period (D.metric.jet t) D.κ D.direction
            D.coercivity D.coercivity_pos
      (D.metric_pos t)) (rawSource_oddReflection period hq D t hL hQ hz hr e)))

end Euler.CorrectionParity
