/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Breakdown.Limit.ChoiceSupport

import Euler.Breakdown.Limit.StageSupport
public import Euler.Vorticity.Confinement.Displacement
import Euler.Vorticity.Transport.Packet

/-!
# Vorticity of every packet stays in one ball

Every constructed stage has initial velocity supported in the closed ball of radius `2`: the first
stage by `Euler.PacketInductionScales.Scales.firstStage_initial_support`, and each forward or
joined successor because its correction keeps the common initial support. Hence the initial
vorticity of every stage lies in the same ball. Vorticity is transported by the particle map, so
it vanishes along trajectories starting where it vanishes. With the uniform displacement bound of
`Euler.Vorticity.Confinement.Displacement`, the vorticity of every selected packet stays in the
ball of radius `2 + particleDisplacementCap` for its whole horizon.
`Euler.Vorticity.Confinement.Canonical` passes this bound to the maximal solution, for the
exclusion of global solutions in `Euler.euler_breakdown_R3`; the paper has no counterpart of it.

## Main results

* `EulerPacketInduction.packets_initial_curl_support`: the initial vorticity of every packet lies
  in the closed ball of radius `2`
* `EulerPacketInduction.support_subset_of_transport`: a transported quantity stays supported in
  the image of its initial support
* `EulerPacketInduction.packets_vorticity_support`: the vorticity of every packet lies in the
  closed ball of radius `2 + particleDisplacementCap`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Theorem 1.1.
-/

public section

noncomputable section

namespace EulerPacketInduction.Stage

open Set Euler.ParentPacketFrames Euler.PacketSupport Euler.PacketInductionScales
  Euler.PacketLowConstants Euler.ParentNeighborThreshold Euler.PacketSourceScaleSequence

variable {q : ℕ} {B : ℝ} {S : Scales (q : ℝ) B}

/-- The joined successor of a stage with initial velocity supported in the ball of radius `2` has
the same property. -/
private theorem joinedNext_initial_support {n : ℕ} (P : Stage S n) (hn : n ≠ 0)
    (hq : requiredExponent ≤ q) (hB : commonThreshold gradientConstant hessianConstant ≤ B)
    (hP : tsupport (fun x ↦ P.state.evolution.velocity (0, x)) ⊆ Metric.closedBall 0 2) :
    tsupport (fun x ↦ (P.joinedNext hn hq hB).state.evolution.velocity (0,x)) ⊆
      Metric.closedBall 0 2 :=
  GeometryJoinedChoice.initial_support (P.joinedInput hn hq hB) P.restrictedState
    (frequency S.J S.X n) (S.normal_frequency n) (supportScale S.J S.X (n+1))
    (S.support_pos (n+1)) (S.supportScale_le_one (n+1)) (P.chooseJoined hn hq hB) symmetric hP

/-- Every successor of a stage with initial velocity supported in the ball of radius `2` has the
same property. -/
private theorem successor_initial_support {n : ℕ} (P : Stage S n)
    (hq : requiredExponent ≤ q) (hB : commonThreshold gradientConstant hessianConstant ≤ B)
    (hP : tsupport (fun x ↦ P.state.evolution.velocity (0, x)) ⊆ Metric.closedBall 0 2) :
    tsupport (fun x ↦ (P.successor hq hB).state.evolution.velocity (0,x)) ⊆
      Metric.closedBall 0 2 := by
  cases n with
  | zero => exact P.forwardNext_initial_support hq hB hP
  | succ n => exact P.joinedNext_initial_support (Nat.succ_ne_zero n) hq hB hP

end EulerPacketInduction.Stage

namespace EulerPacketInduction

open Set Euler.ParentPacketFrames Euler.PacketInductionScales Euler.PacketLowConstants
  Euler.ParentNeighborThreshold EulerMeanCutoffCurl

variable {q : ℕ} {B : ℝ} (S : Scales (q : ℝ) B) (hq : requiredExponent ≤ q)
  (hB : commonThreshold gradientConstant hessianConstant ≤ B)

/-- Every stage has initial velocity supported in the ball of radius `2`. -/
private theorem stages_initial_support (n : ℕ) :
    tsupport (fun x ↦ (stages S hq hB n).state.evolution.velocity (0,x)) ⊆
      Metric.closedBall 0 2 := by
  induction n with
  | zero => exact S.firstStage_initial_support
  | succ n ih => exact (stages S hq hB n).successor_initial_support hq hB ih

/-- Every stage has initial vorticity supported in the ball of radius `2`. -/
private theorem stages_initial_curl_support (n : ℕ) :
    tsupport (vectorCurl (fun x ↦ (stages S hq hB n).state.evolution.velocity (0,x))) ⊆
      Metric.closedBall 0 2 :=
  (EulerMeanVectorIdentities.vectorCurl_support _).trans (stages_initial_support S hq hB n)

/-- Every selected packet has initial vorticity supported in the ball of radius `2`. -/
private theorem packets_initial_curl_support (n : ℕ) :
    tsupport (vectorCurl (fun x ↦ (packets n).state.evolution.velocity (0,x))) ⊆
      Metric.closedBall 0 2 :=
  stages_initial_curl_support constructionScales le_rfl le_rfl n


/-- A transported quantity that starts supported in `K` stays supported in `L` when the particle
map sends `K` into `L`. Only preservation of zero along trajectories is used. -/
private theorem support_subset_of_transport {E F : Type*} [Zero F]
    (X Y : E → E) (w₀ w : E → F) {K L : Set E}
    (hright : ∀ x, X (Y x) = x) (hmap : MapsTo X K L)
    (hinitial : Function.support w₀ ⊆ K)
    (htransport : ∀ a, w₀ a = 0 → w (X a) = 0) :
    Function.support w ⊆ L := by
  classical
  intro x hx
  by_contra houtside
  have ha : Y x ∉ K := fun hy ↦ houtside (hright x ▸ hmap hy)
  have hzero : w₀ (Y x) = 0 := by
    by_contra hne
    exact ha (hinitial (Function.mem_support.mpr hne))
  have h := htransport (Y x) hzero
  rw [hright x] at h
  exact (Function.mem_support.mp hx) h

/-- At every time of its horizon, the vorticity of packet `n` is supported in the ball of radius
`2 + particleDisplacementCap`. -/
theorem packets_vorticity_support (n : ℕ)
    (t : Icc (0 : ℝ) (packets n).parent.T) :
    tsupport (vectorCurl (fun x ↦ (packets n).state.evolution.velocity (t,x))) ⊆
      Metric.closedBall 0 (2 + particleDisplacementCap constructionScales le_rfl le_rfl) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  exact support_subset_of_transport ((packets n).parent.position t)
    ((packets n).state.evolution.inverse.field t)
    (vectorCurl (fun x ↦ (packets n).state.evolution.velocity (0,x)))
    (vectorCurl (fun x ↦ (packets n).state.evolution.velocity (t,x)))
    ((packets n).state.evolution.inverse.right_inverse t)
    (packets_position_mapsTo_closedBall 2 n t)
    ((subset_tsupport _).trans (packets_initial_curl_support n))
    (fun a ha ↦ (packets n).state.evolution.curl_eq_zero_along_position a ha t)

end EulerPacketInduction
