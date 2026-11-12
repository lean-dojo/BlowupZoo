/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Breakdown.Limit.ChoiceSupport
public import Euler.Construction.Base

/-!
# Initial support of the first stage

The initial velocity of the restricted base state is supported in the closed ball of radius two,
since the base datum is. The first packet adds an initial increment supported inside the packet
support, so the initial velocity of the first child is also supported in the ball of radius two.
`firstStage_initial_support` states this for the first stage of the induction scales, where the
support bookkeeping of the induction starts.

## Main results

* `packetBase_initial_support`: the initial velocity of the restricted base state is supported in
  the closed ball of radius two
* `FirstPacketChoice.initial_support`: the initial velocity of a first-packet child is supported in
  the closed ball of radius two
* `Euler.PacketInductionScales.Scales.firstStage_initial_support`: the initial velocity of the first
  induction stage is supported in the closed ball of radius two

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 5.6 and 6.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 16.2, 16.3 and 18.
-/

public section

noncomputable section

namespace Euler.BaseDatum

open Set Euler.ParentPacketFrames Euler.PacketSupport Euler.PacketSourceFrequency

/-- The initial velocity of the restricted base state is supported in the closed ball of radius
two. -/
private theorem packetBase_initial_support (β : ℝ) (hβ : |β| ≤ 1) (ell : ℝ)
    (hell : 0 < ell) (hell1 : ell ≤ 1) (T : ℝ) (hT : 0 < T) (hTB : T ≤ initialTime) :
    tsupport (fun x ↦ (packetBaseState β hβ ell hell hell1 T hT hTB).evolution.velocity (0,x)) ⊆
      Metric.closedBall 0 2 := by
  let A := packetBaseParent β hβ ell hell hell1 T hT hTB
  let S := packetBaseState β hβ ell hell hell1 T hT hTB
  have he : (fun x ↦ S.evolution.velocity (0,x))=velocity (linear β) := by
    funext x
    have hm := S.evolution.velocity_match A.zeroTime x
    rw [A.position_initial] at hm
    exact hm.symm.trans (initial_velocity β hβ ell hell hell1 x)
  rw [he]
  exact velocity_support _

namespace FirstPacketChoice

variable {β : ℝ} {hβ : |β| ≤ 1} {ell : ℝ} {hell : 0 < ell} {hell1 : ell ≤ 1}
  {T : ℝ} {hT : 0 < T} {hTB : T ≤ initialTime}
  {δ : ℝ} {hδ : 0 < δ} {hchild k : ℝ} {hk : UniversalFrequency k}
  {nextEll : ℝ} {hnext : 0 < nextEll} {hnext1 : nextEll ≤ 1}
  (F : FirstPacketChoice β hβ ell hell hell1 T hT hTB δ hδ hchild k hk nextEll hnext hnext1)

/-- The initial velocity of a first-packet child is supported in the closed ball of radius two. -/
theorem initial_support :
    tsupport (fun x ↦ F.state.evolution.velocity (0,x)) ⊆ Metric.closedBall 0 2 := by
  let A := packetBaseParent β hβ ell hell hell1 T hT hTB
  let S := packetBaseState β hβ ell hell hell1 T hT hTB
  let H := packetBaseLowBounds β hβ ell hell hell1 T hT hTB
  have hd := A.exactForwardPacket_initial_increment_support H
    firstNormal firstNormal_unit firstFrame support compact δ hδ firstCoordinate
    (subset_refl _) (δ*hchild) (truncation k) F.hn k hk.four F.Q S.evolution.inverse
    rfl (subset_halfBall.trans Metric.ball_subset_closedBall) S.evolution.velocity
  change tsupport ((fun x ↦ F.state.evolution.velocity (0,x))-
    (fun x ↦ S.evolution.velocity (0,x))) ⊆ Metric.closedBall 0 (ell/2) at hd
  exact support_of_difference (fun x ↦ S.evolution.velocity (0,x))
    (fun x ↦ F.state.evolution.velocity (0,x)) 2
    (packetBase_initial_support β hβ ell hell hell1 T hT hTB)
    (hd.trans (Metric.closedBall_subset_closedBall (by linarith only [hell1])))

end FirstPacketChoice
end Euler.BaseDatum

namespace Euler.PacketInductionScales.Scales

open Set

variable {c B : ℝ} (S : Scales c B)

/-- The initial velocity of the first induction stage is supported in the closed ball of radius
two. -/
theorem firstStage_initial_support :
    tsupport (fun x ↦ S.firstStage.state.evolution.velocity (0,x)) ⊆ Metric.closedBall 0 2 :=
  (S.first.packet S.one_le_J).initial_support

end Euler.PacketInductionScales.Scales
