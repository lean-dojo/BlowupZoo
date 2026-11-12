/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Transverse.History.Lipschitz

public import Euler.Construction.Parent.Budgets.Packet.Neighbor.Bounds
public import Euler.Packets.Parent.Data.JoinedInput
public import Euler.Construction.Stage.Geometry.Source.Data

/-!
# The activation history keeps the label scale

Moving between neighbouring labels changes the activation history of a parent frame by a spatial
derivative, and every such derivative carries one factor of the parent scale `ℓ`. The initial frame,
its time derivative and the history curvature have label derivatives at most the difference costs of
`Euler.Construction.Parent.Budgets.Packet.Neighbor.Bounds` times `ℓ`.
`initialHistoryDifferenceScaleCost` collects these into the history difference bound, using only
zeroth norms of the restricted source coefficients and the older frame, never an estimate on the new
primary. `neighborScaleCost` is the resulting neighbour coefficient with the factor `ℓ` removed, and
`source_neighbor_scale` and `source_totalError_bound` bound the neighbour cost and the total error
of the frame by it. This is the geometric stability estimate of §5.5 of the paper, where the
variation across the new packet support carries the factor `ℓ`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 15.2 to 15.5.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames.LabelData

open Set InnerProductSpace ContinuousLinearMap Euler.PacketParentLabelBounds
  Euler.TransverseBoundedFrame Euler.TransverseFrameCoordinates Euler.TransversePacketProvider
  Euler.PacketActivationHistory Euler.TransverseHistoryBounds Euler.TimeIntervalRestriction
  Euler.PacketSourceGeometry
open scoped BoundedContinuousFunction

variable {G : Parent} (L : LabelData G)
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (m : ℝ^3) (hm : ‖m‖ = 1) (R : U ≃ₗᵢ[ℝ] referencePlane m)
  (S : Set ℝ^3) (hS : IsCompact S) (H : LowBounds G)
  (τ : ℝ) (hτ : 0 < τ) (hτT : τ < G.T)

omit [CompleteSpace U] in
/-- The label derivative of the initial frame is at most `frameDifferenceCost ℓ`. -/
private theorem initial_frame_derivative_norm :
    ‖((G.transverseData m hm R S hS).initial τ hτ hτT.le).frame.derivative.field‖ ≤
      L.frameDifferenceCost*G.ell := by
  unfold frameDifferenceCost
  refine L.derivative_norm_le_scaled _ (frameAmplitude_nonneg L.K) fun t x ↦ ?_
  exact coefficient_derivative_bound m R G.frame 1 _ (L.frame_scaled_bound 1)
    (initialInclusion G.T τ hτT.le t) x

omit [CompleteSpace U] in
/-- The label derivative of the initial frame derivative is at most `firstDifferenceCost ℓ`. -/
private theorem initial_first_derivative_norm :
    ‖((G.transverseData m hm R S hS).initial τ hτ hτT.le).frameDerivative.derivative.field‖ ≤
      L.firstDifferenceCost*G.ell := by
  unfold firstDifferenceCost
  refine L.derivative_norm_le_scaled _ (gradientAmplitude_nonneg L.K) fun t x ↦ ?_
  exact coefficient_derivative_bound m R G.first 1 _ (L.first_scaled_bound 1)
    (initialInclusion G.T τ hτT.le t) x

omit [CompleteSpace U] in
/-- The label derivative of the history curvature is at most `strainDifferenceCost ℓ`. -/
private theorem initial_curvature_derivative_norm :
    ‖(G.historyOn H m hm R S hS τ hτ hτT).H.derivative.field‖ ≤
      L.strainDifferenceCost*G.ell := by
  unfold strainDifferenceCost
  refine L.derivative_norm_le_scaled _
    (mul_nonneg (by positivity) (gradientAmplitude_nonneg L.K)) fun t x ↦ ?_
  exact L.curvature_scaled_bound 1 (initialInclusion G.T τ hτT.le t) x

/-- The coefficient of `ℓ` in the history difference bound. All zeroth norms are those of the
restricted source coefficients. -/
@[expose] def initialHistoryDifferenceScaleCost : ℝ :=
  let D := (G.transverseData m hm R S hS).initial τ hτ hτT.le
  let B := G.historyOn H m hm R S hS τ hτ hτT
  historyDifferenceCost τ D.frameLower ‖D.frame.field‖ ‖D.frameDerivative.field‖
    (τ*‖D.frameDerivative.field‖+‖D.frame.field‖) (1+τ^2*‖B.H.field‖)
    (historyTransportCost (D := D)) L.frameDifferenceCost L.firstDifferenceCost
        L.strainDifferenceCost

omit [CompleteSpace U] in
/-- The history label difference cost is at most `initialHistoryDifferenceScaleCost ℓ`. -/
private theorem initial_history_derivative_scale :
    historyLabelDifferenceCost (G.historyOn H m hm R S hS τ hτ hτT) ≤
      L.initialHistoryDifferenceScaleCost m hm R S hS H τ hτ hτT*G.ell := by
  apply historyDifferenceCost_le_scale
  · exact hτ.le
  · exact ((G.transverseData m hm R S hS).initial τ hτ hτT.le).frameLower_pos.le
  · positivity
  · positivity
  · exact add_nonneg (mul_nonneg hτ.le (norm_nonneg _)) (norm_nonneg _)
  · positivity
  · exact historyTransportCost_nonneg
  · exact L.initial_frame_derivative_norm m hm R S hS τ hτ hτT
  · exact L.initial_first_derivative_norm m hm R S hS τ hτ hτT
  · exact L.initial_curvature_derivative_norm m hm R S hS H τ hτ hτT

/-- The neighbour coefficient of a parent frame after extracting the factor `ℓ` from the parent
spatial derivative estimates. -/
@[expose] def neighborScaleCost
    (P : ParentFrame (G.transverseData m hm R S hS) τ) (CM CH : ℝ) : ℝ :=
  L.strainDifferenceCost+
    3*L.normalDifferenceCost/(P.rayScale hτ hτT*P.epsilon)+
    2*(L.initialHistoryDifferenceScaleCost m hm R S hS H τ hτ hτT)*
      P.terminalBound CM CH/P.epsilon

omit [CompleteSpace U] in
/-- The neighbour cost of a parent frame is at most `neighborScaleCost ℓ`. -/
theorem source_neighbor_scale
    (P : ParentFrame (G.transverseData m hm R S hS) τ) (CM CH : ℝ)
    (hCH : 0 ≤ CH) (hshear : 0 < P.shear) (heps : 0 < P.epsilon) :
    P.neighborCost hτ hτT (G.historyOn H m hm R S hS τ hτ hτT) CM CH ≤
      L.neighborScaleCost m hm R S hS H τ hτ hτT P CM CH*G.ell := by
  have hray := Guards.rayScale_pos hτ hτT P
  have hterminal : 0 ≤ P.terminalBound CM CH := by
    unfold ParentFrame.terminalBound Euler.TransverseActivationSelection.activationConstant
    positivity [(G.transverseData m hm R S hS).inverseBound_pos]
  have hn := L.source_normal_derivative_norm m hm R S hS
  have hm' := L.source_strain_derivative_norm m hm R S hS
  have hh := L.initial_history_derivative_scale m hm R S hS H τ hτ hτT
  unfold ParentFrame.neighborCost neighborScaleCost
  calc
    _ ≤ L.strainDifferenceCost*G.ell+
        3*(L.normalDifferenceCost*G.ell)/(P.rayScale hτ hτT*P.epsilon)+
        2*(L.initialHistoryDifferenceScaleCost m hm R S hS H τ hτ hτT*G.ell)*
          P.terminalBound CM CH/P.epsilon := by gcongr
    _ = _ := by ring

omit [CompleteSpace U] in
/-- The total error of a parent frame is at most the frame error plus the scaled neighbour cost. -/
theorem source_totalError_bound
    (P : ParentFrame (G.transverseData m hm R S hS) τ) (CM CH ρ e n : ℝ)
    (hCH : 0 ≤ CH) (hshear : 0 < P.shear) (heps : 0 < P.epsilon)
    (hρ : 0 ≤ ρ) (herr : P.error ≤ e)
    (hn : L.neighborScaleCost m hm R S hS H τ hτ hτT P CM CH * G.ell * ρ ≤ n) :
    P.totalError hτ hτT (G.historyOn H m hm R S hS τ hτ hτT) CM CH ρ ≤ e+n := by
  exact add_le_add herr ((mul_le_mul_of_nonneg_right
    (L.source_neighbor_scale m hm R S hS H τ hτ hτT P CM CH hCH hshear heps) hρ).trans hn)

end Euler.ParentPacketFrames.LabelData
