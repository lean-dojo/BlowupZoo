/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Fields.Tower.SmoothTimeField
public import Euler.Correction.AllOrder.Drift.Pressure.Bounds
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The correction as a smooth time field

The constructed all-order correction and its time derivative are smooth bounded coefficients on the
cover, packaged as smooth time fields. The second is the time derivative of the first. Their bounds
come from the weighted Sobolev estimates of the construction.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.AllOrderDriftCorrection

open Set Euler.LiftedGradientSpace Euler.AllOrderCorrectionData
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {hT : 0 < T} {A : Data P T}

/-- Local shortcut for the `NormedAddCommGroup` instance on the `n`-multilinear maps. -/
private local instance (n : ℕ) : NormedAddCommGroup (LiftTangent [×n]→L[ℝ] ℝ^3) := inferInstance
/-- Local shortcut for the `NormedSpace` instance on the `n`-multilinear maps. -/
private local instance (n : ℕ) : NormedSpace ℝ (LiftTangent [×n]→L[ℝ] ℝ^3) := inferInstance
/-- Local shortcut for the `NormedAddCommGroup` instance on bounded maps into `n`-multilinear maps.
-/
private local instance (n : ℕ) : NormedAddCommGroup
    (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] ℝ^3)) := inferInstance
/-- Local shortcut for the `NormedSpace` instance on bounded maps into `n`-multilinear maps. -/
private local instance (n : ℕ) : NormedSpace ℝ
    (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] ℝ^3)) := inferInstance

/-- The all-order correction as a smooth time field on the cover. -/
@[expose] def Budget.correctionCoefficient (B : Budget P hT A) :
    SmoothTimeField (Icc (0 : ℝ) T) LiftTangent (ℝ^3) :=
  (B.fieldTower P).toSmoothTimeField

/-- The time derivative of the correction as a smooth time field on the cover. -/
@[expose] def Budget.correctionDerivativeCoefficient (B : Budget P hT A) :
    SmoothTimeField (Icc (0 : ℝ) T) LiftTangent (ℝ^3) :=
  (B.timeDerivativeTower P).toSmoothTimeField

/-- The second time field is the time derivative of the correction. -/
theorem Budget.correctionCoefficient_timeDerivative (B : Budget P hT A) :
    SmoothTimeField.TimeDerivative T hT.le (B.correctionCoefficient P)
      (B.correctionDerivativeCoefficient P) :=
  (B.fieldTower P).toSmoothTimeField_timeDerivative_of_interior (B.timeDerivativeTower P)
    hT.le 6 (by norm_num) (B.fieldTower_hasDerivAt_timeDerivativeTower P 6 le_rfl)

end Euler.AllOrderDriftCorrection
