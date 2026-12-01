/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Sobolev.Pressure.Resolvent

public import Euler.Original.Correction.Equation.Evolution.Local

/-!
# Source and pressure of the correction equation

The raw source is the residual plus the nonlinear increment, without pressure. The correction
pressure is the unique coercive gradient solution with the sign of (3.51); it lies in the closed
lifted gradient space, and the projected source is the raw source plus the coefficient-weighted
pressure.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.CorrectionOperators

open MeasureTheory InnerProductSpace Set Euler.LiftedGradientSpace Euler.SpatialSobolevInverse
  Euler.CylinderSobolevSpace Euler.SobolevCoefficientPressure Euler.QuadraticSource
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The non-pressure residual and nonlinear increment in the correction equation (3.51). -/
@[expose] def CorrectionData.rawSource {q : ℕ} {T : Type*} [TopologicalSpace T]
    (D : CorrectionData period q T) (hq : 6 ≤ q) (t : T)
    (e : SobolevSpace period (q + 1)) : SobolevSpace period q :=
  (D.coefficients period hq).forcing t + (D.coefficients period hq).linear t e +
    (D.coefficients period hq).quadratic t e e

/-- The correction pressure is the unique coercive gradient solution with the sign of
the correction equation (3.51). -/
@[expose] def CorrectionData.pressure {q : ℕ} {T : Type*} [TopologicalSpace T]
    (D : CorrectionData period q T) (hq : 6 ≤ q) (t : T)
    (e : SobolevSpace period (q + 1)) : SobolevSpace period q :=
  -(pressureSobolevOperator period (D.metric.jet t) D.κ D.direction D.coercivity D.coercivity_pos
    (D.metric_pos t) (D.rawSource period hq t e))

/-- The pressure belongs to the closed lifted gradient space. -/
theorem CorrectionData.pressure_mem_gradient {q : ℕ} {T : Type*} [TopologicalSpace T]
    (D : CorrectionData period q T) (hq : 6 ≤ q) (t : T) (e : SobolevSpace period (q + 1)) :
    value period (D.pressure period hq t e) ∈ gradientSpace period D.κ D.direction := by
  change -value period (pressureSobolevOperator period (D.metric.jet t) D.κ D.direction D.coercivity
    D.coercivity_pos (D.metric_pos t) _) ∈ _
  exact (gradientSpace period D.κ D.direction).neg_mem
    (pressureSobolev_mem_gradient period (D.metric.jet t) D.κ D.direction D.coercivity
          D.coercivity_pos (D.metric_pos t) _)

/-- The projected source equals the non-pressure source plus the coefficient-weighted
pressure. -/
theorem CorrectionData.source_value {q : ℕ} {T : Type*} [TopologicalSpace T]
    (D : CorrectionData period q T) (hq : 6 ≤ q) (t : T) (e : SobolevSpace period (q + 1)) :
    value period ((D.coefficients period hq).apply t e) =
      -value period (D.rawSource period hq t e) -
        (D.metric.coefficient t).operator (value period (D.pressure period hq t e)) := by
  change -value period (projectedSourceOperator period (D.metric.jet t) D.κ D.direction D.coercivity
    D.coercivity_pos (D.metric_pos t) (D.rawSource period hq t e)) = _
  rw [projectedSourceOperator_value]
  change -(value period (D.rawSource period hq t e) -
    (D.metric.coefficient t).operator
        ((D.metric.coefficient t).pressure D.κ D.direction D.coercivity D.coercivity_pos
      (D.metric_pos t) (value period (D.rawSource period hq t e)))) =
    -value period (D.rawSource period hq t e) - (D.metric.coefficient t).operator
      (-value period (pressureSobolevOperator period (D.metric.jet t) D.κ D.direction D.coercivity
        D.coercivity_pos (D.metric_pos t) (D.rawSource period hq t e)))
  rw [map_neg, pressureSobolevOperator_value]
  abel

end Euler.CorrectionOperators
