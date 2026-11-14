/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Lifted.Coefficient

/-!
# Oddness of the lifted coefficient

The parent flow is odd, so `F`, `M` and `H` are even in `y`, and uniqueness of the linear inverses
makes the velocity coefficients odd (§3.5). The parity is carried to the corrected lifted
velocity. An `L²` field fixed by the reflection has an odd continuous representative
(`pointField_odd`). With the parity data of the correction, the corrected field tower and the
lifted coefficient are odd.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.AllOrderCorrectionData.FieldTower

open Set Euler.LiftedGradientSpace Euler.CylinderReflection Euler.CorrectionAssembly

variable {P T : ℝ} [Fact (0 < P)] (A : FieldTower P T)

/-- A field tower fixed by `−reflection` has odd point fields. -/
private theorem pointField_odd
    (ho : ∀ t, -reflection P (A.field t) = A.field t) (t : Icc (0 : ℝ) T) :
    Function.Odd (A.pointField t) :=
  continuous_representative_odd P (A.field t) (A.pointField t) (ho t)
    (Continuous.uncurry_left t A.pointField_joint_continuous) (A.pointField_ae t)

end Euler.AllOrderCorrectionData.FieldTower

namespace Euler.AllOrderDriftCorrection

open Set Euler.AllOrderCorrectionData Euler.LiftedGradientSpace Euler.CylinderReflection
  Euler.CorrectionAssembly Euler.PacketCylinderField Euler.PacketProfileRecursion

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {hT : 0 < T} {A : Data P T}
  (B : Budget P hT A)

/-- The corrected field tower is fixed by `−reflection` when the correction has the parity data. -/
private theorem Budget.correctedFieldTower_odd (E : ParityData P A) (t : Icc (0 : ℝ) T) :
    -reflection P ((B.correctedFieldTower P).field t)=(B.correctedFieldTower P).field t := by
  change -reflection P (A.approximation.field t+B.commonPath P t)=
    A.approximation.field t+B.commonPath P t
  rw [map_add, neg_add, E.approximation, B.commonPath_odd P E]

/-- The lifted packet coefficient is odd. -/
theorem Budget.liftedPacketCoefficient_odd {raw : VectorField}
    (G : Field P T raw) (hG : A.approximation = G.toFieldTower)
    (E : ParityData P A) (t : Icc (0 : ℝ) T) :
    Function.Odd ((B.liftedPacketCoefficient P G).field t : LiftTangent → LiftTangent) := by
  intro z
  rw [B.liftedPacketCoefficient_eq_corrected P G hG,
    B.liftedPacketCoefficient_eq_corrected P G hG]
  have hc : coveringMap P (-z) = -coveringMap P z := by rfl
  rw [hc, (B.correctedFieldTower P).pointField_odd (B.correctedFieldTower_odd P E) t]
  exact (Euler.LiftedTransportTrace.transportLinear A.κ A.direction).map_neg _

end Euler.AllOrderDriftCorrection
