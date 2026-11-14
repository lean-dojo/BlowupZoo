/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Parent.Renewal.ScaleCosts
public import Euler.Construction.Stage.Geometry.Forward.LowBounds

/-!
# Renewal errors on the scale sequence

The fixed scalar envelope `renewalCost` of `Euler.Construction.Parent.Renewal.ScaleCosts` bounds the
coupling and tilt errors of the low geometry for both source branches: the joined branch with
positive history (`Guards`) and the zero-history forward branch (`ForwardGuards`). The inputs are
the existing frame error and neighbor cost at the scheduled scales; the new coupling and tilt are
outputs.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.7.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 14 and 17.2.
-/

public section

noncomputable section

namespace Euler.ParentRenewalScale

open Euler.PacketMovingFrame Euler.PacketSourceScaleChoice

/-- From `σ² x² ≤ 2` it follows that `σ x ≤ 2`. -/
private theorem sigma_mul_le_two {σ x : ℝ} (h : σ ^ 2 * x ^ 2 ≤ 2) : σ*x ≤ 2 := by nlinarith

end Euler.ParentRenewalScale

namespace Euler.PacketSourceGeometry.Guards

open Set Euler.PacketMovingFrame Euler.TransversePacketProvider Euler.PacketSourceScaleChoice
  Euler.PacketSourceScaleSequence Euler.PacketSourceScaleNormalForm Euler.PacketSourceScales
  Euler.ParentRenewalScale

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T} {P : ParentFrame D τ}
  {H : HistoryData (D.initial τ hτ hτT.le)} (A : Guards hτ hτT P H)
  (hball : (1 / 2 : ℝ) ≤ A.radius)

/-- For the joined branch, the coupling and tilt errors of the low geometry are at most
`renewalCost J D0 C c CF X n` when the frame parameters sit at their scheduled values. -/
theorem renewal_errors_on_scales
    (J D0 : ℕ) (hJ : 2 ≤ J) (C c CF X a : ℝ) (hC : 1 ≤ C) (hCF : 1 ≤ CF)
    (hX : 1 ≤ X) (ha : a ≤ 2) (n : ℕ)
    (haMatch : P.a = a) (hShear : P.shear = previousShear J X n)
    (hTheta : P.horizon ≤ sourceTheta J C (scaleSequence J X) n)
    (hG : P.G ≤ CF * (1 + olderShear J X n))
    (hError : P.error ≤ priorError J D0 X n)
    (hNeighbor : P.neighborCost hτ hτT H A.CM A.CH * A.radius ≤ neighborError J D0 X c n)
    (hY : A.y = (scaleSequence J X (n + 1))⁻¹)
    (hSigma : P.sigma ^ 2 * (scaleSequence J X n) ^ 2 ≤ 2) :
    (A.lowGeometry hball).couplingError ≤ renewalCost J D0 C c CF X n ∧
      (A.lowGeometry hball).tiltError ≤ renewalCost J D0 C c CF X n := by
  apply geometryErrors_le_renewalCost (A.lowGeometry hball) J D0 hJ C c CF X a hC hCF hX ha n
  · change P.epsilon=epsilon J X a n
    simp only [ParentFrame.epsilon,epsilon,haMatch,hShear]
  · exact hTheta
  · exact hG
  · exact add_le_add hError hNeighbor
  · exact hY
  · exact sigma_mul_le_two hSigma

end Euler.PacketSourceGeometry.Guards

namespace Euler.PacketSourceGeometry.ForwardGuards

open Set Euler.PacketMovingFrame Euler.TransversePacketProvider Euler.PacketSourceScaleChoice
  Euler.PacketSourceScaleSequence Euler.PacketSourceScaleNormalForm Euler.PacketSourceScales
  Euler.ParentRenewalScale

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {P : ParentFrame D 0} (A : ForwardGuards P)
  (hball : (1 / 2 : ℝ) ≤ A.radius)

/-- For the forward branch, the coupling and tilt errors of the low geometry are at most
`renewalCost J D0 C c CF X n` when the frame parameters sit at their scheduled values. -/
theorem renewal_errors_on_scales
    (J D0 : ℕ) (hJ : 2 ≤ J) (C c CF X a : ℝ) (hC : 1 ≤ C) (hCF : 1 ≤ CF)
    (hX : 1 ≤ X) (ha : a ≤ 2) (n : ℕ)
    (haMatch : P.a = a) (hShear : P.shear = previousShear J X n)
    (hTheta : P.horizon ≤ sourceTheta J C (scaleSequence J X) n)
    (hG : P.G ≤ CF * (1 + olderShear J X n))
    (hError : P.error ≤ priorError J D0 X n)
    (hNeighbor : ‖D.M.derivative.field‖ * A.radius ≤ neighborError J D0 X c n)
    (hY : A.y = (scaleSequence J X (n + 1))⁻¹)
    (hSigma : P.sigma ^ 2 * (scaleSequence J X n) ^ 2 ≤ 2) :
    (A.lowGeometry hball).couplingError ≤ renewalCost J D0 C c CF X n ∧
      (A.lowGeometry hball).tiltError ≤ renewalCost J D0 C c CF X n := by
  apply geometryErrors_le_renewalCost (A.lowGeometry hball) J D0 hJ C c CF X a hC hCF hX ha n
  · change P.epsilon=epsilon J X a n
    simp only [ParentFrame.epsilon,epsilon,haMatch,hShear]
  · exact hTheta
  · exact hG
  · exact add_le_add hError hNeighbor
  · exact hY
  · exact sigma_mul_le_two hSigma

end Euler.PacketSourceGeometry.ForwardGuards
