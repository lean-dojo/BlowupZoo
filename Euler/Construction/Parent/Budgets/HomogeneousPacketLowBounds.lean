/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Stage.Child.ForwardLowBounds
public import Euler.Construction.Stage.First.LowBounds

/-!
# Low-order bounds for the first homogeneous packet

The first packet (§5.6 of the paper) is homogeneous: its amplitude is `δ * hchild`, the desired
initial shear times `δ`. `HomogeneousSourceErrors ev ep` states that the gradients of the
normalized packet velocity and pressure gradient are within `ev` and `ep` of the rank-one shear and
pressure terms. Given these errors, the size bound `|n| |v| ≤ firstRatio` and nonnegative flux,
`exactHomogeneousPacket_low_bounds` bounds the velocity gradient, the pressure Hessian and its
quadratic form for the exact packet at every time.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 16.2 and 16.3.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames.Evolution

open Set InnerProductSpace ContinuousLinearMap Euler.TransverseFrameCoordinates
  Euler.TransversePacketProvider Euler.AllOrderCorrectionData Euler.AllOrderDriftCorrection
  Euler.PacketCorrectionCoefficients Euler.PacketForwardFactorization Euler.PacketTerminalDatum
open scoped ContDiff Gradient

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

variable (δ hchild : ℝ) (ξ : U) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hhchild : 0 ≤ hchild)

/-- The two source errors of the homogeneous packet: the velocity gradient within `ev` of the
shear term and the pressure Hessian within `ep` of the pressure term, both on the normalized
packet that defines the child. -/
@[expose] def HomogeneousSourceErrors (ev ep : ℝ) : Prop :=
  E.ShearErrors m hm J support hSupport B residual k (δ*hchild) δ
    (canonicalVelocity (A.transverseData m hm J support hSupport) ξ) ev ep

include hk hδ hδ1 hhchild in
/-- Velocity gradient, pressure Hessian and pressure quadratic-form bounds for the exact
homogeneous packet, from the source errors and bounds on the old state. -/
theorem exactHomogeneousPacket_low_bounds
    (ev ep CM CH Kupper : ℝ)
    (herr : E.HomogeneousSourceErrors m hm J support hSupport B residual k δ hchild ξ ev ep)
    (hsize : ∀ (s : Icc (0 : ℝ) A.T) y,
      ‖(A.transverseData m hm J support hSupport).normal.field s y‖ *
        ‖canonicalVelocity (A.transverseData m hm J support hSupport) ξ s y‖ ≤
          Euler.PacketFirstLowBounds.firstRatio)
    (hflux : ∀ (s : Icc (0 : ℝ) A.T) y,
      0 ≤ ⟪(A.transverseData m hm J support hSupport).normal.field s y,
        (A.transverseData m hm J support hSupport).M.field s y
          (canonicalVelocity (A.transverseData m hm J support hSupport) ξ s y)⟫_ℝ)
    (t : Icc (0 : ℝ) A.T) (x : ℝ^3)
    (hCM : ‖fderiv ℝ (fun y ↦ E.velocity (t, y)) x‖ ≤ CM)
    (hCH : ‖fderiv ℝ (E.force t) x‖ ≤ CH)
    (hupper : ∀ z, ⟪fderiv ℝ (E.force t) x z, z⟫_ℝ ≤ Kupper * ‖z‖ ^ 2) :
    ‖fderiv ℝ
    (fun y ↦ A.exactPacketVelocity m hm J support hSupport B residual k E.inverse.field E.velocity
      (t,y)) x‖ ≤
      CM+hchild*Euler.PacketFirstLowBounds.firstRatio+ev ∧
    ‖fderiv ℝ
    (∇
      (fun y ↦ A.exactPacketPressure m hm J support hSupport B residual k E.inverse.field
        E.pressure (t,y))) x‖ ≤
      CH+2*CM*(hchild*Euler.PacketFirstLowBounds.firstRatio)+ep ∧
    ∀ z,
      ⟪fderiv ℝ
        (∇
          (fun y ↦ A.exactPacketPressure m hm J support hSupport B residual k E.inverse.field
            E.pressure (t,y))) x z,z⟫_ℝ ≤
      (Kupper+2*CM*δ*(hchild*Euler.PacketFirstLowBounds.firstRatio)+ep)*‖z‖^2 := by
  have hr0 : 0 ≤ Euler.PacketFirstLowBounds.firstRatio :=
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hsize t 0)
  obtain ⟨hv, hp, hq⟩ := E.exactPacket_whole_horizon_low_bounds_of_shear m hm J support hSupport B
    residual k hk (δ*hchild) δ hchild Euler.PacketFirstLowBounds.firstRatio 0 _ (fun _ ↦ 2)
    (mul_nonneg hδ.le hhchild) hδ hδ1 hhchild hr0 le_rfl
    (fun s _ y ↦ by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hsize s y) (mul_nonneg hδ.le hhchild))
    (fun s _ y ↦ hflux s y) (fun _ h ↦ absurd h (by norm_num)) ev ep CM CH Kupper herr t x hCM
    hCH hupper
  exact ⟨hv.trans_eq (by ring), hp.trans_eq (by ring), fun z ↦ (hq z).trans_eq (by ring)⟩

end Euler.ParentPacketFrames.Evolution
