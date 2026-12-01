/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Stage.Child.ForwardLowBounds

/-!
# Gradient increments of the initialized packet

Adding the exact packet changes the velocity gradient by the size of the rank-one shear term plus
the correction error, as in the gradient increment (3.13) of Claim 1 of Proposition 3.1. On the
joined branch the size is `hchild * badRatio`, valid for scaled times up to one and in particular
at time zero. On the forward branch it is `hchild * earlyRatio`. These increments are the costs
summed in §5.5 of the paper to keep the initial gradient bound (5.5) at the next stage.

## Main results

* `norm_le_of_shear_error`: if the shear amplitude times `|r| |w|` is at most `δ` times a size, a
  matrix within `ev` of the shear term has norm at most `size + ev`.
* `exactPacket_gradient_increment_of_shear`: the increment where the primary size is bounded.
* `exactPacket_initial_gradient_increment`, `exactForwardPacket_initial_gradient_increment`: the
  increments at time zero on the joined and on the forward branch.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.5 and Proposition 3.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 13.1 and 15.2 to 15.5.
-/

public section

noncomputable section

namespace Euler.PacketPhysicalLowBounds

open Euler.PeriodicProfile
open Euler.PacketCofactor (EndSpace)

/-- A matrix within `ev` of a shear term whose size is at most `δ size` has norm at most
`size + ev`. -/
private theorem norm_le_of_shear_error (V : EndSpace) (amp δ θ ev size : ℝ) (r w : ℝ^3)
    (hamp : 0 ≤ amp) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsize : amp * (‖r‖ * ‖w‖) ≤ δ * size)
    (herr : ‖V - shearTerm amp (deriv (profile δ) θ) r w‖ ≤ ev) : ‖V‖ ≤ size+ev := by
  have hshear : ‖shearTerm amp (deriv (profile δ) θ) r w‖ ≤ size :=
    (shearTerm_norm_le amp _ δ r w hamp (profile_deriv_abs δ hδ hδ1 θ)).trans
      ((div_le_iff₀ hδ).2 (by nlinarith only [hsize]))
  have h := norm_of_remainder V 0 (shearTerm amp (deriv (profile δ) θ) r w) ev
    (by simpa only [sub_zero] using herr)
  simp only [norm_zero,zero_add] at h
  exact h.trans (add_le_add hshear le_rfl)

end Euler.PacketPhysicalLowBounds

namespace Euler.ParentPacketFrames.Evolution

open Set InnerProductSpace ContinuousLinearMap Euler.TransverseFrameCoordinates
  Euler.TransversePacketProvider Euler.AllOrderCorrectionData Euler.AllOrderDriftCorrection
  Euler.PacketCorrectionCoefficients Euler.PacketSourceGeometry Euler.PacketMovingFrame
  Euler.PacketPhysicalLowBounds Euler.PeriodicProfile Euler.SpatialCutoffs Euler.PacketTerminalDatum
open scoped ContDiff

variable {A : Parent} (E : Evolution A)

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (m : ℝ^3) (hm : ‖m‖ = 1) (J : U ≃ₗᵢ[ℝ] referencePlane m)
  (support : Set ℝ^3) (hSupport : IsCompact support)
  {κ : ℝ} {hκ : |κ| ≤ 1} {Z R : FieldTower period A.T}
  (B : Budget period A.T_pos
      (correctionData (A.transverseData m hm J support hSupport) period κ hκ Z R))
  (residual : ApproximationResidual period A.T_pos
    (correctionData (A.transverseData m hm J support hSupport) period κ hκ Z R))
  (k : ℝ) (hk : k * κ = 1)

include hk in
omit [CompleteSpace U] in
/-- Where the primary size is at most `δ s`, the exact packet changes the velocity gradient by at
most `s + ev`. -/
private theorem exactPacket_gradient_increment_of_shear (a δ s : ℝ) (v : ℝ → ℝ^3 → ℝ^3)
    (ha : 0 ≤ a) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ev ep : ℝ)
    (herr : E.ShearErrors m hm J support hSupport B residual k a δ v ev ep)
    (t : Icc (0 : ℝ) A.T) (x : ℝ^3)
    (hsize : ∀ y,
      a * (‖(A.transverseData m hm J support hSupport).normal.field t y‖ * ‖v t y‖) ≤ δ * s) :
    ‖fderiv ℝ
    (fun y ↦ A.exactPacketVelocity m hm J support hSupport B residual k E.inverse.field E.velocity
      (t,y)) x-
      fderiv ℝ (fun y ↦ E.velocity (t,y)) x‖ ≤ s+ev := by
  rw [(E.exactPacket_derivative_split m hm J support hSupport B residual k hk t
      x).1,add_sub_cancel_left]
  exact norm_le_of_shear_error _ a δ _ ev s _ _ ha hδ hδ1 (hsize _) (herr t (A.ell⁻¹ • x)).1

section Joined

variable {τ : ℝ} {hτ : 0 < τ} {hτT : τ < A.T}
  {F : ParentFrame (A.transverseData m hm J support hSupport) τ}
  {H : HistoryData ((A.transverseData m hm J support hSupport).initial τ hτ hτT.le)}
  (G : Guards hτ hτT F H) (hball : (1 / 2 : ℝ) ≤ G.radius)
  (hs : tsupport innerCutoff ⊆ support) (hδ : 0 < G.δ) (hδ1 : G.δ ≤ 1)

include hk hδ hδ1 in
/-- On the joined branch the exact packet changes the initial velocity gradient by at most
`hchild * badRatio + ev`. -/
theorem exactPacket_initial_gradient_increment
    (ev ep : ℝ) (herr : E.SourceErrors m hm J support hSupport B residual k G hball hs ev ep)
    (x : ℝ^3) :
    ‖fderiv ℝ
    (fun y ↦ A.exactPacketVelocity m hm J support hSupport B residual k E.inverse.field E.velocity
      (0,y)) x-
      fderiv ℝ (fun y ↦ E.velocity (0,y)) x‖ ≤ G.hchild*G.badRatio+ev := by
  have ht : scaledTime τ F.a F.epsilon (A.zeroTime : ℝ) ≤ 1 := by
    change (F.a/F.epsilon)*(0-τ) ≤ 1
    have h : (F.a/F.epsilon)*(0-τ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg G.a_pos.le G.epsilon_pos.le)
        (by linarith only [hτ])
    linarith only [h]
  exact E.exactPacket_gradient_increment_of_shear m hm J support hSupport B residual k hk _ G.δ _ _
    (G.primaryAmplitude_nonneg hball) hδ hδ1 ev ep herr A.zeroTime x
    (fun y ↦ by simpa only [mul_assoc] using G.bad_primary_size hball A.zeroTime ht y hs)

end Joined

section Forward

variable {F : ParentFrame (A.transverseData m hm J support hSupport) 0}
  (G : ForwardGuards F) (hball : (1 / 2 : ℝ) ≤ G.radius)
  (hδ : 0 < G.δ) (hδ1 : G.δ ≤ 1)

include hk hδ hδ1 in
/-- On the forward branch the exact packet changes the initial velocity gradient by at most
`hchild * earlyRatio + ev`. -/
theorem exactForwardPacket_initial_gradient_increment
    (ev ep : ℝ) (herr : E.ForwardSourceErrors m hm J support hSupport B residual k G hball ev ep)
    (x : ℝ^3) :
    ‖fderiv ℝ
    (fun y ↦ A.exactPacketVelocity m hm J support hSupport B residual k E.inverse.field E.velocity
      (0,y)) x-
      fderiv ℝ (fun y ↦ E.velocity (0,y)) x‖ ≤ G.hchild*G.earlyRatio+ev := by
  have ht : scaledTime 0 F.a F.epsilon (A.zeroTime : ℝ) ≤ 1 := by
    change (F.a/F.epsilon)*(0-0) ≤ 1
    norm_num
  exact E.exactPacket_gradient_increment_of_shear m hm J support hSupport B residual k hk _ G.δ _ _
    (G.primaryAmplitude_nonneg hball) hδ hδ1 ev ep herr A.zeroTime x
    (fun y ↦ by simpa only [mul_assoc] using G.early_primary_size hball A.zeroTime ht y)

end Forward

end Euler.ParentPacketFrames.Evolution
