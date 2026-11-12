/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Breakdown.Limit

/-!
# Support of the initial datum

The oscillatory initial increments are supported in `|a| ≤ ℓⱼ/2` and the mean increments in
`|a| ≤ 2`, so together with the base datum all supports lie in a fixed ball (§6.1). The limit
datum `u₀` of (6.3) is therefore supported in the closed ball of radius `2`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 6.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 18.
-/

public section

noncomputable section

namespace EulerPacketInduction.Stage

open Set Euler.PacketInductionScales Euler.PacketLowConstants Euler.ParentNeighborThreshold
  Euler.PacketSourceScaleChoice Euler.NormalPacketParameters Euler.PacketInitial EulerLpTranslation
  EulerLpTranslation.SmoothL2Field

variable {q : ℕ} {B : ℝ} {S : Scales (q : ℝ) B} (P : ∀ n, Stage S n)
  (hq : requiredExponent ≤ q) (hB : commonThreshold gradientConstant hessianConstant ≤ B)

/-- If the base datum is supported in the ball of radius `2`, so is the limit datum. -/
private theorem initialDataLimit_support
    (hbase : tsupport (initialBase P).field ⊆ Metric.closedBall 0 2) :
    tsupport (initialDataLimit P hq hB).field ⊆ Metric.closedBall 0 2 := by
  let tail := initialLimit (initialTailInput P hq hB) (S.J+1)
    (by have h := S.stage_large; omega) (sourceConstant 4) 320 (sourceConstant_pos 4)
    (by norm_num) 20 1000 (scaleSequence S.J S.X 1) (S.one_le_scaleSequence 1)
    (initialTail_parameter P hq hB) (initialTail_scale P hq hB) (initialTail_sigma P hq hB)
    (four_le_frequency (S := S)) (initialTail_frequency P hq hB)
  have htail : tsupport tail.field ⊆ Metric.closedBall 0 2 :=
    initialLimit_support (initialTailInput P hq hB) (S.J+1)
      (by have h := S.stage_large; omega) (sourceConstant 4) 320 (sourceConstant_pos 4)
      (by norm_num) 20 1000 (scaleSequence S.J S.X 1) (S.one_le_scaleSequence 1)
      (initialTail_parameter P hq hB) (initialTail_scale P hq hB) (initialTail_sigma P hq hB)
      (four_le_frequency (S := S)) (initialTail_frequency P hq hB)
  change tsupport ((initialBase P).field+tail.field) ⊆ Metric.closedBall 0 2
  exact (tsupport_add _ _).trans (union_subset hbase htail)

/-- The same support statement, with the base datum given by the first packet at time zero. -/
theorem initialDataLimit_support_of_physical
    (hbase : tsupport (fun x ↦ (P 1).state.evolution.velocity (0, x)) ⊆ Metric.closedBall 0 2) :
    tsupport (initialDataLimit P hq hB).field ⊆ Metric.closedBall 0 2 := by
  apply initialDataLimit_support P hq hB
  have he : (initialBase P).field=(fun x ↦ (P 1).state.evolution.velocity (0, x)) :=
    funext (fun x ↦ ((P 1).state.regularity.velocity_match (P 1).parent.zeroTime x).symm)
  rwa [he]

end EulerPacketInduction.Stage
