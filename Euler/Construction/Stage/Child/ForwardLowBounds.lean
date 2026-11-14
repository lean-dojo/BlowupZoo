/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Stage.Child.LowBounds
public import Euler.Construction.Stage.Geometry.Forward.LowBounds
public import Euler.Packets.Forward.Primary.Shear

/-!
# Low bounds of the time-zero child

The amplification stage at time zero keeps the sharp physical derivative bound and the upper
pressure bound (5.4). On the early interval the exponential gain survives, and on the good
interval the upper pressure estimate keeps its extra factor `δ`.

## Main definitions

* `Euler.ParentPacketFrames.Evolution.ForwardSourceErrors`: the errors of (3.13) and (3.14) on the
  normalized forward packet.

## Main results

* `Euler.ParentPacketFrames.Evolution.exactForwardPacket_whole_horizon_low_bounds`: the gradient,
  Hessian and one-sided Hessian bounds of the child on the whole horizon, with the sum of the good
  and early ratios.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.2 and 5.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2, 13.1 and 15.1.
-/

public section

noncomputable section

namespace Euler.PacketPhysicalLowBounds

open Set InnerProductSpace ContinuousLinearMap Euler.TransversePacketProvider
  Euler.PacketForwardFactorization

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (ξ : U) (a slope : ℝ)

/-- The pressure term is the forward pressure coefficient times the slope. -/
theorem forwardPressureTerm_eq_coefficient (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    pressureTerm a slope (D.M.field t x) (D.normal.field t x)
      (canonicalVelocity D ξ t x) =
    (Euler.PacketForwardShear.pressureCoefficient D ξ a t x*slope) •
      rankOne ℝ (D.normal.field t x) (D.normal.field t x) := by
  unfold pressureTerm Euler.PacketForwardShear.pressureCoefficient
  congr 1
  ring

end Euler.PacketPhysicalLowBounds

namespace Euler.ParentPacketFrames.Evolution

open Set InnerProductSpace ContinuousLinearMap Euler.TransverseFrameCoordinates
  Euler.TransversePacketProvider Euler.AllOrderCorrectionData Euler.AllOrderDriftCorrection
  Euler.PacketCorrectionCoefficients Euler.PacketSourceGeometry Euler.PacketMovingFrame
  Euler.PacketGeometryLowBounds Euler.PacketPhysicalLowBounds Euler.PacketForwardFactorization
  Euler.PacketTerminalDatum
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

variable {F : ParentFrame (A.transverseData m hm J support hSupport) 0}
  (G : ForwardGuards F) (hball : (1 / 2 : ℝ) ≤ G.radius)
  (hδ : 0 < G.δ) (hδ1 : G.δ ≤ 1)

/-- The errors of (3.13) and (3.14), expressed on the normalized packet that defines the physical
child. They are the two errors supplied by the packet choice. -/
@[expose] def ForwardSourceErrors (ev ep : ℝ) : Prop :=
  E.ShearErrors m hm J support hSupport B residual k (G.primaryAmplitude hball) G.δ
    (canonicalVelocity (A.transverseData m hm J support hSupport) G.initialCoordinate) ev ep

include hk hδ hδ1 in
/-- On the whole horizon the child bounds hold with the sum `goodRatio + G.earlyRatio` of the two
ratios. In the one-sided Hessian bound the factor `δ` stays on the good ratio. -/
theorem exactForwardPacket_whole_horizon_low_bounds
    (ev ep CM CH Kupper : ℝ)
    (herr : E.ForwardSourceErrors m hm J support hSupport B residual k G hball ev ep)
    (hCM : ∀ (t : Icc (0 : ℝ) A.T) x, ‖fderiv ℝ (fun y ↦ E.velocity (t, y)) x‖ ≤ CM)
    (hCH : ∀ (t : Icc (0 : ℝ) A.T) x, ‖fderiv ℝ (E.force t) x‖ ≤ CH)
    (hupper : ∀ (t : Icc (0 : ℝ) A.T) x z, ⟪fderiv ℝ (E.force t) x z, z⟫_ℝ ≤ Kupper * ‖z‖ ^ 2)
    (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    ‖fderiv ℝ
        (fun y ↦ A.exactPacketVelocity m hm J support hSupport B residual k E.inverse.field
          E.velocity (t, y)) x‖ ≤
      CM+G.hchild*(goodRatio+G.earlyRatio)+ev ∧
    ‖fderiv ℝ
        (∇
          (fun y ↦ A.exactPacketPressure m hm J support hSupport B residual k E.inverse.field
            E.pressure (t, y))) x‖ ≤
      CH+2*CM*G.hchild*(goodRatio+G.earlyRatio)+ep ∧
    ∀ z,
        ⟪fderiv ℝ
            (∇
              (fun y ↦ A.exactPacketPressure m hm J support hSupport B residual k E.inverse.field
                E.pressure (t, y))) x z, z⟫_ℝ ≤
      (Kupper+2*CM*G.hchild*(G.δ*goodRatio+G.earlyRatio)+ep)*‖z‖^2 :=
  E.exactPacket_whole_horizon_low_bounds_of_shear m hm J support hSupport B residual k hk
    (G.primaryAmplitude hball) G.δ G.hchild goodRatio G.earlyRatio _ (scaledTime 0 F.a F.epsilon)
    (G.primaryAmplitude_nonneg hball) hδ hδ1 G.child_nonneg goodRatio_pos.le G.earlyRatio_nonneg
    (fun t ht y ↦ G.good_primary_size hball t ht y)
    (fun t ht y ↦ G.good_primary_flux hball t ht y)
    (fun t ht y ↦ G.early_primary_size hball t ht y) ev ep CM CH Kupper herr t x (hCM t x)
    (hCH t x) (hupper t x)

end Euler.ParentPacketFrames.Evolution
