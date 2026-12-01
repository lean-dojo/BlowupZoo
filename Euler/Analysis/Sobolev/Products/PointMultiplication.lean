/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Sobolev.Embedding.PointEvaluation
public import Euler.Analysis.Sobolev.Pressure.Coefficient
public import Euler.Analysis.Sobolev.Compatibility.Restriction

/-!
# Point evaluation of coefficient products

Evaluating the continuous representative of a coefficient product at a point gives the
matrix of the coefficient applied to the value of the field there. This lets pointwise
statements about the correction of §3.6 pass through coefficient multiplication.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.SobolevPointMultiplication

open MeasureTheory Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.CylinderSobolev
  Euler.SpatialSobolevInverse Euler.SobolevCoefficientPressure Euler.SobolevPointEvaluation
  Euler.MetricTransport

variable (period : ℝ) [Fact (0 < period)]

/-- Bounded evaluation of a Sobolev coefficient product equals the pointwise matrix product. -/
theorem pointEvaluation_coefficient {q : ℕ} (hq : 3 ≤ q) (G : SmoothCoefficient period)
    (K : CoefficientJet period standardDirection q G) (u : SobolevSpace period q)
    (x : LiftDomain period) :
    pointEvaluation period x (restrictOperator period hq (coefficientSobolevOperator period K u)) =
      G.coefficient x (pointEvaluation period x (restrictOperator period hq u)) := by
  apply pointEvaluation_eq period x _
    (fun y ↦ G.coefficient y (pointEvaluation period y (restrictOperator period hq u)))
  · exact (smoothField_continuous period G.coefficient G.smooth).clm_apply
      (representative_continuous period (restrictOperator period hq u))
  · simp only [value_restrictOperator, coefficientSobolevOperator_value]
    filter_upwards [G.operator_ae (value period u),
      representative_ae period (restrictOperator period hq u)] with y hG hu
    exact hG.trans (congrArg (G.coefficient y) hu)

end Euler.SobolevPointMultiplication
