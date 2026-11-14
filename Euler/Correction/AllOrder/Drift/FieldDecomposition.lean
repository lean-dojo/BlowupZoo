/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Correction.AllOrder.Drift.Graph
public import Euler.Analysis.Fields.Tower.Algebra
public import Euler.Packets.Initialized.ExactLifted

/-!
# Pointwise decomposition of the corrected fields

The corrected velocity is the approximation plus the correction, and the corrected pressure is the
approximate pressure plus the correction pressure, as towers and pointwise. The identities are
stated for the exact packet built from the residual identity.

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

open Set Euler.AllOrderCorrectionData Euler.LiftedGradientSpace

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {hT : 0 < T} {A : Data P T}
  (B : Budget P hT A)

/-- The corrected field tower is the approximation plus the correction tower. -/
theorem Budget.correctedFieldTower_eq :
    B.correctedFieldTower P = A.approximation.add (B.fieldTower P) := by rfl

/-- The corrected pressure tower is the approximate pressure plus the correction pressure. -/
private theorem Budget.correctedPressureTower_eq (R : ApproximationResidual P hT A) :
    B.correctedPressureTower P R = R.pressure.add (B.pressureTower P) := rfl

/-- Pointwise, the corrected field is the approximation plus the correction. -/
private theorem Budget.correctedFieldTower_pointField (t : Icc (0 : ℝ) T) (x : LiftDomain P) :
    (B.correctedFieldTower P).pointField t x =
      A.approximation.pointField t x + B.pointField P t x := by
  rw [B.correctedFieldTower_eq P, FieldTower.add_pointField,
    B.correctionTower_pointField P t]

/-- Pointwise, the corrected pressure is the approximate pressure plus the correction pressure. -/
private theorem Budget.correctedPressureTower_pointField (R : ApproximationResidual P hT A)
    (t : Icc (0 : ℝ) T) (x : LiftDomain P) :
    (B.correctedPressureTower P R).pointField t x =
      R.pressure.pointField t x + B.pointPressure P t x := by
  rw [B.correctedPressureTower_eq P R, FieldTower.add_pointField,
    B.pressureTower_pointField P t]

/-- The exact packet velocity is the approximation plus the correction. -/
theorem exactPacketOfResidual_velocity_pointField (R : ApproximationResidual P hT A)
    (t : Icc (0 : ℝ) T) (x : LiftDomain P) :
    (exactPacketOfResidual P B R).velocity.pointField t x =
      A.approximation.pointField t x + B.pointField P t x :=
  B.correctedFieldTower_pointField P t x

/-- The exact packet pressure is the approximate pressure plus the correction pressure. -/
theorem exactPacketOfResidual_pressure_pointField (R : ApproximationResidual P hT A)
    (t : Icc (0 : ℝ) T) (x : LiftDomain P) :
    (exactPacketOfResidual P B R).pressure.pointField t x =
      R.pressure.pointField t x + B.pointPressure P t x :=
  B.correctedPressureTower_pointField P R t x

end Euler.AllOrderDriftCorrection
