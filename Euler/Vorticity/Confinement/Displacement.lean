/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction

/-!
# Uniform confinement of the constructed particle maps

Each successor stage changes particle labels by a map whose displacement is at most `k_n^{−1/4}`,
with `k_n = frequency J X n`. The child particle map is the parent map composed with this change of
labels, so the displacements add, with no factor from the parent derivative. Summing over stages
gives a displacement bound `particleDisplacementCap = ‖X₀ − id‖ + δ` for every stage, where `δ`
bounds `∑ₙ k_n^{−1/4}` in the scale data. Every stage therefore maps the ball of radius `R` of
initial labels into the ball of radius `R + particleDisplacementCap`.
`Euler.Vorticity.Confinement.Stages` combines this with the transport of vorticity. The bound
serves only the vorticity confinement of `Euler.Vorticity.Confinement.Canonical`, which belongs to
the Comparator transfer and not to the paper.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Theorem 1.1.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames.Parent

open Set Euler.GraphInvariantFlow

variable (A : Euler.ParentPacketFrames.Parent)
  {P : ℝ} [Fact (0 < P)] (G : Euler.PhysicalGraphFlowBounds.Data P A.T)
  (k : ℝ) (m : ℝ^3) (hgraph : ∀ t z, graphConstraint k m (G.A.field t z) = 0)
  (nextEll : ℝ) (hnext : 0 < nextEll) (hnext1 : nextEll ≤ 1)

/-- If the parent displacement is at most `M` and the change of labels is at most `δ`, the child
displacement is at most `M + δ`. -/
private theorem child_displacement_norm_le {M δ : ℝ}
    (hparent : ∀ (t : Icc (0 : ℝ) A.T) (x : ℝ^3), ‖A.displacement.field t x‖ ≤ M)
    (hsmall : ∀ (t : Icc (0 : ℝ) A.T) (x : ℝ^3),
      ‖(G.displacementField k m A.ell A.ell_pos t).field x‖ ≤ δ)
    (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    ‖(A.child G k m hgraph nextEll hnext hnext1).displacement.field t x‖ ≤ M + δ := by
  change ‖(Euler.ChildParticleTime.displacement A.displacement
    (G.physicalDisplacementCoefficient k m A.ell)).field t x‖ ≤ M + δ
  simp only [Euler.ChildParticleTime.displacement_apply,
    G.physicalDisplacementCoefficient_eq k m A.ell A.ell_pos]
  exact (norm_add_le _ _).trans (add_le_add (hparent t _) (hsmall t x))

end Euler.ParentPacketFrames.Parent

namespace EulerPacketInduction.Stage

open Set Finset Euler.ParentPacketFrames Euler.PacketInductionScales Euler.PacketSourceScaleSequence
  Euler.PacketLowConstants Euler.ParentNeighborThreshold Euler.TimeIntervalRestriction

variable {q : ℕ} {B : ℝ} {S : Scales (q : ℝ) B}

/-- The forward successor of stage `0` adds at most `k₀^{−1/4}` to the displacement. -/
private theorem forwardNext_displacement_norm_le (P : Stage S 0)
    (hq : requiredExponent ≤ q) (hB : commonThreshold gradientConstant hessianConstant ≤ B)
    {M : ℝ}
    (hparent : ∀ (t : Icc (0 : ℝ) P.parent.T) (x : ℝ^3),
      ‖P.parent.displacement.field t x‖ ≤ M)
    (t : Icc (0 : ℝ) (P.forwardNext hq hB).parent.T) (x : ℝ^3) :
    ‖(P.forwardNext hq hB).parent.displacement.field t x‖ ≤
      M + (frequency S.J S.X 0)^(-(1/4 : ℝ)) := by
  let F := P.chooseForward hq hB
  exact P.restrictedParent.child_displacement_norm_le F.flow (frequency S.J S.X 0)
    (P.forwardInput hq hB).normal F.graph (supportScale S.J S.X 1)
    (S.support_pos 1) (S.supportScale_le_one 1)
    (fun s y ↦ hparent (initialInclusion P.parent.T P.nextHorizon P.nextHorizon_le s) y)
    F.displacement_bound t x

/-- The joined successor of stage `n ≠ 0` adds at most `k_n^{−1/4}` to the displacement. -/
private theorem joinedNext_displacement_norm_le {n : ℕ} (P : Stage S n) (hn : n ≠ 0)
    (hq : requiredExponent ≤ q) (hB : commonThreshold gradientConstant hessianConstant ≤ B)
    {M : ℝ}
    (hparent : ∀ (t : Icc (0 : ℝ) P.parent.T) (x : ℝ^3),
      ‖P.parent.displacement.field t x‖ ≤ M)
    (t : Icc (0 : ℝ) (P.joinedNext hn hq hB).parent.T) (x : ℝ^3) :
    ‖(P.joinedNext hn hq hB).parent.displacement.field t x‖ ≤
      M + (frequency S.J S.X n)^(-(1/4 : ℝ)) := by
  let F := P.chooseJoined hn hq hB
  exact P.restrictedParent.child_displacement_norm_le F.flow (frequency S.J S.X n)
    (P.joinedInput hn hq hB).normal F.graph (supportScale S.J S.X (n+1))
    (S.support_pos (n+1)) (S.supportScale_le_one (n+1))
    (fun s y ↦ hparent (initialInclusion P.parent.T P.nextHorizon P.nextHorizon_le s) y)
    F.displacement_bound t x

/-- Every successor of stage `n` adds at most `k_n^{−1/4}` to the displacement. -/
private theorem successor_displacement_norm_le {n : ℕ} (P : Stage S n)
    (hq : requiredExponent ≤ q) (hB : commonThreshold gradientConstant hessianConstant ≤ B)
    {M : ℝ}
    (hparent : ∀ (t : Icc (0 : ℝ) P.parent.T) (x : ℝ^3),
      ‖P.parent.displacement.field t x‖ ≤ M)
    (t : Icc (0 : ℝ) (P.successor hq hB).parent.T) (x : ℝ^3) :
    ‖(P.successor hq hB).parent.displacement.field t x‖ ≤
      M + (frequency S.J S.X n)^(-(1/4 : ℝ)) := by
  cases n with
  | zero => exact P.forwardNext_displacement_norm_le hq hB hparent t x
  | succ n => exact P.joinedNext_displacement_norm_le (Nat.succ_ne_zero n) hq hB hparent t x

end EulerPacketInduction.Stage

namespace EulerPacketInduction

open Set Finset Euler.ParentPacketFrames Euler.PacketInductionScales Euler.PacketSourceScaleSequence
  Euler.PacketLowConstants Euler.ParentNeighborThreshold

variable {q : ℕ} {B : ℝ} (S : Scales (q : ℝ) B) (hq : requiredExponent ≤ q)
  (hB : commonThreshold gradientConstant hessianConstant ≤ B)

/-- The displacement of stage `n` is at most `‖X₀ − id‖ + ∑_{i<n} k_i^{−1/4}`. -/
private theorem stages_displacement_norm_le_partial_sum (n : ℕ) :
    ∀ (t : Icc (0 : ℝ) (stages S hq hB n).parent.T) (x : ℝ^3),
      ‖(stages S hq hB n).parent.displacement.field t x‖ ≤
        ‖(stages S hq hB 0).parent.displacement.field‖ +
          ∑ i ∈ range n, (frequency S.J S.X i)^(-(1/4 : ℝ)) := by
  induction n with
  | zero =>
    intro t x
    simpa only [range_zero,sum_empty,add_zero] using
      (BoundedContinuousFunction.norm_coe_le_norm
        ((stages S hq hB 0).parent.displacement.field t) x).trans
          (ContinuousMap.norm_coe_le_norm (stages S hq hB 0).parent.displacement.field t)
  | succ n ih =>
    intro t x
    rw [sum_range_succ, ← add_assoc]
    exact (stages S hq hB n).successor_displacement_norm_le hq hB ih t x

/-- The uniform displacement bound `‖X₀ − id‖ + δ` for all stages. -/
def particleDisplacementCap : ℝ := ‖(stages S hq hB 0).parent.displacement.field‖ + S.δ

/-- Every stage has displacement at most `particleDisplacementCap`. -/
private theorem stages_displacement_norm_le (n : ℕ)
    (t : Icc (0 : ℝ) (stages S hq hB n).parent.T) (x : ℝ^3) :
    ‖(stages S hq hB n).parent.displacement.field t x‖ ≤ particleDisplacementCap S hq hB := by
  exact (stages_displacement_norm_le_partial_sum S hq hB n t x).trans
    (add_le_add le_rfl (S.correction_series.sum_range_le n))

/-- Every stage maps the ball of radius `R` into the ball of radius
`R + particleDisplacementCap`. -/
private theorem stages_position_mapsTo_closedBall (R : ℝ) (n : ℕ)
    (t : Icc (0 : ℝ) (stages S hq hB n).parent.T) :
    MapsTo ((stages S hq hB n).parent.position t) (Metric.closedBall 0 R)
      (Metric.closedBall 0 (R + particleDisplacementCap S hq hB)) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
  exact (norm_add_le _ _).trans
    (add_le_add hx (stages_displacement_norm_le S hq hB n t x))

/-- The selected packets map the ball of radius `R` into the ball of radius
`R + particleDisplacementCap`. -/
theorem packets_position_mapsTo_closedBall (R : ℝ) (n : ℕ)
    (t : Icc (0 : ℝ) (packets n).parent.T) :
    MapsTo ((packets n).parent.position t) (Metric.closedBall 0 R)
      (Metric.closedBall 0 (R + particleDisplacementCap constructionScales le_rfl le_rfl)) :=
  stages_position_mapsTo_closedBall constructionScales le_rfl le_rfl R n t

end EulerPacketInduction
