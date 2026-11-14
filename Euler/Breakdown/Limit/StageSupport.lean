/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Breakdown.Limit.ChoiceSupport

public import Euler.Breakdown.Limit.FirstPacketSupport
public import Euler.Construction.Stage.Successor.Forward

/-!
# Support of the first stage

The base used by the initial limit is the first forward packet over the first packet state
(§5.6). Its initial velocity is supported in the closed ball of radius `2`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 5.6 and 6.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 16.2, 16.3 and 18.
-/

public section

noncomputable section

namespace EulerPacketInduction.Stage

open Set Euler.ParentPacketFrames Euler.PacketSupport Euler.PacketInductionScales
  Euler.PacketLowConstants Euler.ParentNeighborThreshold Euler.PacketSourceScaleSequence

variable {q : ℕ} {B : ℝ} {S : Scales (q : ℝ) B} (P : Stage S 0)
  (hq : requiredExponent ≤ q) (hB : commonThreshold gradientConstant hessianConstant ≤ B)

/-- If the initial velocity of a stage is supported in the closed ball of radius `2`, so is that of
its forward successor. -/
theorem forwardNext_initial_support
    (hP : tsupport (fun x ↦ P.state.evolution.velocity (0, x)) ⊆ Metric.closedBall 0 2) :
    tsupport (fun x ↦ (P.forwardNext hq hB).state.evolution.velocity (0, x)) ⊆
      Metric.closedBall 0 2 :=
  GeometryForwardChoice.initial_support (P.forwardInput hq hB) P.restrictedState
    (frequency S.J S.X 0) (S.normal_frequency 0) (supportScale S.J S.X 1)
    (S.support_pos 1) (S.supportScale_le_one 1) (P.chooseForward hq hB) symmetric hP

end EulerPacketInduction.Stage

namespace Euler.PacketInductionScales.Scales

open Set Euler.PacketLowConstants Euler.ParentNeighborThreshold

variable {q : ℕ} {B : ℝ} (S : Scales (q : ℝ) B)
  (hq : requiredExponent ≤ q) (hB : commonThreshold gradientConstant hessianConstant ≤ B)

/-- The initial velocity of the first forward stage is supported in the closed ball of radius
`2`. -/
theorem firstForwardStage_initial_support :
    tsupport (fun x ↦ (S.firstStage.forwardNext hq hB).state.evolution.velocity (0, x)) ⊆
      Metric.closedBall 0 2 :=
  S.firstStage.forwardNext_initial_support hq hB S.firstStage_initial_support

end Euler.PacketInductionScales.Scales
