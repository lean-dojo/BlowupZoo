/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Fields.Tower.CanonicalGraph
public import Euler.Correction.Assembly.SourceTower
public import Euler.Correction.AllOrder.Drift.Pressure.Basic

/-!
# Canonical representatives of the correction towers

The canonical pointwise fields of the correction tower and of the pressure tower are the
representatives chosen by bounded evaluation. This identifies them on every continuous phase graph
and for every cylinder word.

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

open Set MeasureTheory Euler.AllOrderCorrectionData

variable (P : ℝ) [Fact (0 < P)]
  {T : ℝ} {hT : 0 < T} {A : Data P T}
  (B : Budget P hT A)
  (θ : ℝ^3 → AddCircle P) (hθ : Continuous θ)

/-- The canonical field of the correction tower is the chosen pointwise correction. -/
theorem Budget.correctionTower_pointField (t : Icc (0 : ℝ) T) :
    (B.fieldTower P).pointField t = B.pointField P t :=
  (B.fieldTower P).pointField_unique t (B.pointField P t)
    (Continuous.uncurry_left t (B.pointField_joint_continuous P)) (B.pointField_ae P t)

/-- The canonical field of the pressure tower is the chosen pointwise pressure. -/
theorem Budget.pressureTower_pointField (t : Icc (0 : ℝ) T) :
    (B.pressureTower P).pointField t = B.pointPressure P t :=
  (B.pressureTower P).pointField_unique t (B.pointPressure P t)
    (Continuous.uncurry_left t (B.pointPressure_joint_continuous P)) (B.pointPressure_ae P t)

end Euler.AllOrderDriftCorrection
