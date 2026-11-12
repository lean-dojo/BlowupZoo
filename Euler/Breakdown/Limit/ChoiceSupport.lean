/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Source.Fields.Constraints.InitialMean

public import Euler.Construction.Parent.Geometry.Choice.Initial

/-!
# Initial support of the chosen packet states

The chosen packet states keep a common compact initial support, the closed ball of radius `2`. The
forward initialized mean contribution is localized even when its boundary coefficient is nonzero,
and a field whose difference from a localized field is localized is itself localized. For both the
forward and the joined geometry choice, a parent state with initial velocity supported in the ball
gives a next state with the same property, and hence with compactly supported initial velocity. This
is the initial support statement of §3.9 of the paper, kept along the stages.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.9.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 12 and 13.2.
-/

public section

noncomputable section

namespace Euler.PacketTerminalDatum

open Set Euler.SpatialCutoffs Euler.TransversePacketProvider Euler.PacketCylinderField

variable (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T = D.T)
  (δ : ℝ) (hδ : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)

include hTime in
/-- The forward initialized mean contribution is supported in the ball of radius `2`. -/
private theorem forwardInitializedInitialMean_support (N : ℕ) (k : ℝ) :
    tsupport (forwardInitializedInitialMean M D δ hδ ξ hs α N k) ⊆ Metric.closedBall 0 2 := by
  apply Euler.PacketInitial.mean_scaled_support k⁻¹ k D.m₀ M.ℓ M.ℓ_pos
  intro i _ θ
  exact source_mean_initial_support M hTime (.forward (InitialData.zero period D))
    (forwardInitializedPrimary D δ hδ ξ hs α) i θ

include hTime in
/-- The forward initialized high and mean contributions share the ball of radius `2` as support. -/
private theorem forwardInitializedInitial_common_support
    (hS : D.support ⊆ Metric.closedBall 0 (1 / 2 : ℝ)) (N : ℕ) (k : ℝ) :
    tsupport (forwardInitializedInitialHigh M D δ hδ ξ hs α N k) ⊆ Metric.closedBall 0 2 ∧
      tsupport (forwardInitializedInitialMean M D δ hδ ξ hs α N k) ⊆ Metric.closedBall 0 2 := by
  refine ⟨(forwardInitializedInitialHigh_support M D hTime δ hδ ξ hs α hS N k).trans ?_,
    forwardInitializedInitialMean_support M D hTime δ hδ ξ hs α N k⟩
  exact Metric.closedBall_subset_closedBall (by have h := M.ℓ_le_one; linarith only [h])

end Euler.PacketTerminalDatum

namespace Euler.ParentPacketFrames

open Set Euler.PacketTerminalDatum Euler.PacketSourceFrequency

/-- If `f` and `g - f` are supported in a ball, so is `g`. -/
theorem support_of_difference (f g : ℝ^3 → ℝ^3) (R : ℝ)
    (hf : tsupport f ⊆ Metric.closedBall 0 R)
    (hd : tsupport (g - f) ⊆ Metric.closedBall 0 R) :
    tsupport g ⊆ Metric.closedBall 0 R := by
  have he : g=f+(g-f) := by ext x; simp only [Pi.add_apply,Pi.sub_apply]; abel_nf
  conv_lhs => rw [he]
  exact (tsupport_add f (g-f)).trans (union_subset hf hd)

namespace GeometryForwardInput

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (I : GeometryForwardInput U)

/-- The initial high and mean fields of a forward input are supported in the ball of radius `2`. -/
theorem initial_support (k : ℝ) :
    tsupport (I.high k) ⊆ Metric.closedBall 0 2 ∧ tsupport (I.mean k) ⊆ Metric.closedBall 0 2 := by
  apply forwardInitializedInitial_common_support I.meanData I.data rfl I.geometry.δ I.delta_pos
    I.geometry.initialCoordinate I.cutoff_support I.alpha ?_ (truncation k) k
  intro x hx
  simpa only [Metric.mem_closedBall,dist_zero_right] using
    I.neighborhood_bound x (I.support_subset hx)

end GeometryForwardInput

namespace GeometryForwardChoice

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (I : GeometryForwardInput U) (S : SmoothState I.parent)
  (k : ℝ) (hk : UniversalFrequency k)
  (nextEll : ℝ) (hnext : 0 < nextEll) (hnext1 : nextEll ≤ 1)
  (F : GeometryForwardChoice I S k hk nextEll hnext hnext1)
  (hSym : ∀ x, -x ∈ I.support ↔ x ∈ I.support)

/-- The forward choice keeps the initial velocity supported in the ball of radius `2`. -/
theorem initial_support
    (hS : tsupport (fun x ↦ S.evolution.velocity (0, x)) ⊆ Metric.closedBall 0 2) :
    tsupport (fun x ↦ (state I S k hk nextEll hnext hnext1 F hSym).evolution.velocity (0,x)) ⊆
      Metric.closedBall 0 2 := by
  rw [state_velocity_initial I S k hk nextEll hnext hnext1 F hSym]
  have h := I.initial_support k
  exact (tsupport_add _ _).trans
    (union_subset hS ((tsupport_add _ _).trans (union_subset h.1 h.2)))

end GeometryForwardChoice

namespace GeometryJoinedChoice

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (I : Euler.PacketInitial.Input U) (S : SmoothState I.parent)
  (k : ℝ) (hk : UniversalFrequency k)
  (nextEll : ℝ) (hnext : 0 < nextEll) (hnext1 : nextEll ≤ 1)
  (F : GeometryJoinedChoice I S k hk nextEll hnext hnext1)
  (hSym : ∀ x, -x ∈ I.support ↔ x ∈ I.support)

/-- The joined choice keeps the initial velocity supported in the ball of radius `2`. -/
theorem initial_support
    (hS : tsupport (fun x ↦ S.evolution.velocity (0, x)) ⊆ Metric.closedBall 0 2) :
    tsupport (fun x ↦ (state I S k hk nextEll hnext hnext1 F hSym).evolution.velocity (0,x)) ⊆
      Metric.closedBall 0 2 := by
  rw [state_velocity_initial I S k hk nextEll hnext hnext1 F hSym]
  have h := I.initial_support k
  exact (tsupport_add _ _).trans
    (union_subset hS ((tsupport_add _ _).trans (union_subset h.1 h.2)))

end GeometryJoinedChoice
end Euler.ParentPacketFrames
