/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import PDE.Analysis.Calculus.Gradient

public import Euler.Construction.Parent.Packets.Exact.Pressure
public import Euler.Packets.Parent.Data.ParticleInverse
public import Euler.Packets.Parent.Data.JoinedInput
import Euler.Packets.Flow.ContinuousInverse
import Euler.Packets.Physical.Regularity.Gevrey

/-!
# Field identities for a child packet

The new solution is `u + ℓ w(ℓ⁻¹x)` with pressure `p + ℓ² q(ℓ⁻¹x)`, where `x = X(t,ℓy)` as in (3.5).
The physical velocity gradient and the scalar pressure Hessian keep the size of the normalized
packet. Neither gets a negative power of `ℓ`. The exact packet velocity and pressure are these
rescaled sums of the parent fields and the normalized packet fields.

## Main definitions

* `Euler.PacketPhysicalLowBounds.addVelocity`, `Euler.PacketPhysicalLowBounds.addPressure`: the
  rescaled sums `u + ℓ w(ℓ⁻¹·)` and `p + ℓ² q(ℓ⁻¹·)`.
* `Euler.ParentPacketFrames.Parent.normalizedPacketVelocity`,
  `Euler.ParentPacketFrames.Parent.normalizedPacketPressure`: the packet fields in normalized
  labels.

## Main results

* `Euler.ParentPacketFrames.Parent.exactPacketVelocity_eq_addVelocity`,
  `Euler.ParentPacketFrames.Parent.exactPacketPressure_eq_addPressure`: the exact packet is the
  rescaled sum.
* `Euler.ParentPacketFrames.Parent.exactPacketVelocity_fderiv`,
  `Euler.ParentPacketFrames.Parent.exactPacketPressure_hessian`: its velocity gradient and pressure
  Hessian are those of the parent plus those of the normalized packet at `ℓ⁻¹ x`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.PacketPhysicalLowBounds

open Set InnerProductSpace ContinuousLinearMap Euler.Lagrangian
open scoped Gradient

/-- The rescaled velocity sum `u + ℓ w(ℓ⁻¹·)`. -/
@[expose] def addVelocity (ell : ℝ) (u w : ℝ^3 → ℝ^3) (x : ℝ^3) : ℝ^3 :=
  u x+ell • w (ell⁻¹ • x)

/-- The rescaled pressure sum `p + ℓ² q(ℓ⁻¹·)`. -/
def addPressure (ell : ℝ) (p q : ℝ^3 → ℝ) (x : ℝ^3) : ℝ :=
  p x+ell^2*q (ell⁻¹ • x)

/-- The gradient of the velocity sum is `∇u + (∇w)(ℓ⁻¹·)`. -/
private theorem addVelocity_fderiv (ell : ℝ) (hell : ell ≠ 0) (u w : ℝ^3 → ℝ^3)
    (x : ℝ^3) (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w (ell⁻¹ • x)) :
    fderiv ℝ (addVelocity ell u w) x=fderiv ℝ u x+fderiv ℝ w (ell⁻¹ • x) := by
  have hd := Euler.SpatialRescaling.spatial_derivative ell hell (fun q ↦ w q.2) 0 x hw
  change fderiv ℝ (fun y ↦ ell • w (ell⁻¹ • y)) x=fderiv ℝ w (ell⁻¹ • x) at hd
  have hc : DifferentiableAt ℝ (fun y ↦ ell • w (ell⁻¹ • y)) x :=
    (hw.comp x (ell⁻¹ • ContinuousLinearMap.id ℝ ℝ^3).differentiableAt).const_smul ell
  change fderiv ℝ (fun y ↦ u y+ell • w (ell⁻¹ • y)) x = _
  rw [fderiv_fun_add hu hc, hd]

/-- The gradient of the pressure sum is `∇p + ℓ(∇q)(ℓ⁻¹·)`. -/
private theorem addPressure_gradient (ell : ℝ) (hell : ell ≠ 0) (p q : ℝ^3 → ℝ)
    (x : ℝ^3) (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q (ell⁻¹ • x)) :
    ∇ (addPressure ell p q) x = addVelocity ell (∇ p) (∇ q) x := by
  have hg := Euler.SpatialRescaling.pressure_gradient ell hell (fun z ↦ q z.2) (0, x) hq
  change ∇ (fun y ↦ ell^2*q (ell⁻¹ • y)) x =ell • ∇ q (ell⁻¹ • x) at hg
  have hc : DifferentiableAt ℝ (fun y ↦ ell^2*q (ell⁻¹ • y)) x :=
    (hq.comp x (ell⁻¹ • ContinuousLinearMap.id ℝ ℝ^3).differentiableAt).const_mul _
  change ∇ (fun y ↦ p y+ell^2*q (ell⁻¹ • y)) x = _
  rw [gradient_add _ _ x hp hc, hg]
  rfl

/-- The Hessian of the pressure sum is `∇²p + (∇²q)(ℓ⁻¹·)`. -/
private theorem addPressure_hessian (ell : ℝ) (hell : ell ≠ 0) (p q : ℝ^3 → ℝ)
    (hp : Differentiable ℝ p) (hq : Differentiable ℝ q) (x : ℝ^3)
    (hp1 : DifferentiableAt ℝ (∇ p) x)
    (hq1 : DifferentiableAt ℝ (∇ q) (ell⁻¹ • x)) :
    fderiv ℝ (∇ (addPressure ell p q)) x =
      fderiv ℝ (∇ p) x+fderiv ℝ (∇ q) (ell⁻¹ • x) := by
  have he : ∇ (addPressure ell p q)=addVelocity ell (∇ p) (∇ q) :=
    funext (fun y ↦ addPressure_gradient ell hell p q y (hp y) (hq _))
  rw [he]
  exact addVelocity_fderiv ell hell _ _ x hp1 hq1

end Euler.PacketPhysicalLowBounds

namespace Euler.ParentPacketFrames.Parent

open Set InnerProductSpace ContinuousLinearMap Euler.AllOrderCorrectionData
  Euler.AllOrderDriftCorrection Euler.PacketCorrectionCoefficients Euler.PacketPhysicalTransform
  Euler.GraphPressurePotential Euler.PacketPhysicalLowBounds Euler.TransverseFrameCoordinates
  Euler.PacketPhysicalGevrey Euler.PacketInverseFlowGevrey
open scoped ContDiff Gradient

variable (A : Parent)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (m : ℝ^3) (hm : ‖m‖ = 1) (J : U ≃ₗᵢ[ℝ] referencePlane m)
  (support : Set ℝ^3) (hSupport : IsCompact support)
  {P : ℝ} [Fact (0 < P)] {κ : ℝ} {hκ : |κ| ≤ 1} {Z R : FieldTower P A.T}
  (B : Budget P A.T_pos (correctionData (A.transverseData m hm J support hSupport) P κ hκ Z R))
  (residual : ApproximationResidual P A.T_pos
    (correctionData (A.transverseData m hm J support hSupport) P κ hκ Z R))
  (k : ℝ) (I : ParticleInverse A)


/-- The packet velocity in normalized labels. -/
@[expose] def normalizedPacketVelocity (t : Icc (0 : ℝ) A.T) (x : ℝ^3) : ℝ^3 :=
  κ • A.frame.field t (I.normalized t x)
    ((exactPacketOfResidual P B residual).velocity.pointField t
      (cylinderGraph P k m (I.normalized t x)))

/-- The packet pressure in normalized labels. -/
@[expose] def normalizedPacketPressure (t : Icc (0 : ℝ) A.T) : ℝ^3 → ℝ :=
  (exactPacketOfResidual P B residual).graphPotential k t ∘ I.normalized t


/-- The normalized packet velocity is smooth. -/
private theorem normalizedPacketVelocity_smooth (t : Icc (0 : ℝ) A.T) :
    ContDiff ℝ ∞ (A.normalizedPacketVelocity m hm J support hSupport B residual k I t) := by
  have hi := continuousInverse_contDiff (A.transverseData m hm J support hSupport)
    (fun s x ↦ A.packetPosition (s, x)) I.normalized (fun s x ↦ A.packetPosition_spatial s x)
    I.normalized_right I.normalized_continuous t
  exact (graphReconstruction_contDiff (A.transverseData m hm J support hSupport) P κ k
    (exactPacketOfResidual P B residual).velocity.pointField
    (exactPacketOfResidual P B residual).velocity.pointField_smooth t).comp hi


/-- The normalized packet pressure is smooth. -/
private theorem normalizedPacketPressure_smooth (hk : k * κ = 1) (t : Icc (0 : ℝ) A.T) :
    ContDiff ℝ ∞ (A.normalizedPacketPressure m hm J support hSupport B residual k I t) := by
  exact ((exactPacketOfResidual P B residual).graphPotential_smooth k hk t).comp
    (continuousInverse_contDiff (A.transverseData m hm J support hSupport)
      (fun s x ↦ A.packetPosition (s, x)) I.normalized (fun s x ↦ A.packetPosition_spatial s x)
      I.normalized_right I.normalized_continuous t)


/-- The exact packet velocity is the rescaled velocity sum. -/
theorem exactPacketVelocity_eq_addVelocity (u : ℝ × ℝ^3 → ℝ^3)
    (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    A.exactPacketVelocity m hm J support hSupport B residual k I.field u (t, x) =
      addVelocity A.ell (fun y ↦ u (t, y))
        (A.normalizedPacketVelocity m hm J support hSupport B residual k I t) x := by
  change Euler.SpatialRescaling.velocity A.ell
    (fun q ↦ A.normalizedVelocity u q+physicalVelocity κ k m A.packetFrame
      (exactPacketOfResidual P B residual).rawVelocity (A.packetInverse I.field) q) (t, x)=_
  rw [A.normalizedVelocity_add_restore]
  change u (t, x)+A.ell • physicalVelocity κ k m A.packetFrame
    (exactPacketOfResidual P B residual).rawVelocity (A.packetInverse I.field) (t, A.ell⁻¹ • x) =
      u (t, x)+A.ell •
          A.normalizedPacketVelocity m hm J support hSupport B residual k I t (A.ell⁻¹ • x)
  apply congrArg (fun z ↦ u (t, x)+A.ell • z)
  exact exact_physicalVelocity_eq (A.transverseData m hm J support hSupport)
    (exactPacketOfResidual P B residual) k A.packetFrame (A.packetInverse I.field)
    (A.packetFrame_match m hm J support hSupport) t (A.ell⁻¹ • x)


/-- The exact packet pressure is the rescaled pressure sum. -/
private theorem exactPacketPressure_eq_addPressure (p : ℝ × ℝ^3 → ℝ)
    (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    A.exactPacketPressure m hm J support hSupport B residual k I.field p (t, x) =
      addPressure A.ell (fun y ↦ p (t, y))
        (A.normalizedPacketPressure m hm J support hSupport B residual k I t) x := by
  change A.ell^2*(A.normalizedPressure p (t, A.ell⁻¹ • x)+
    physicalPressure ((exactPacketOfResidual P B residual).rawGraphPotential k)
        (A.packetInverse I.field)
      (t, A.ell⁻¹ • x)) = _
  simp only [A.normalizedPressure_apply, smul_smul, mul_inv_cancel₀ A.ell_pos.ne', one_smul,
    physicalPressure, inverseCoordinates, ExactLiftedPacket.rawGraphPotential,
    projIcc_of_mem A.T_pos.le t.property, normalizedPacketPressure, Function.comp_def,
    ParticleInverse.normalized, addPressure]
  field_simp [A.ell_pos.ne']


/-- The gradient of the exact packet velocity. -/
theorem exactPacketVelocity_fderiv (u : ℝ × ℝ^3 → ℝ^3)
    (t : Icc (0 : ℝ) A.T) (x : ℝ^3)
    (hu : DifferentiableAt ℝ (fun y ↦ u (t, y)) x) :
    fderiv ℝ
        (fun y ↦ A.exactPacketVelocity m hm J support hSupport B residual k I.field u (t, y)) x =
      fderiv ℝ (fun y ↦ u (t, y)) x+
      fderiv ℝ (A.normalizedPacketVelocity m hm J support hSupport B residual k I t)
          (A.ell⁻¹ • x) := by
  rw [show (fun y ↦ A.exactPacketVelocity m hm J support hSupport B residual k I.field u (t, y)) =
    addVelocity A.ell (fun y ↦ u (t, y))
      (A.normalizedPacketVelocity m hm J support hSupport B residual k I t) from
        funext (A.exactPacketVelocity_eq_addVelocity m hm J support hSupport B residual k I u t)]
  exact addVelocity_fderiv A.ell A.ell_pos.ne' _ _ x hu
    ((A.normalizedPacketVelocity_smooth m hm J support hSupport B residual k I t).differentiable
      (by simp) _)


/-- The Hessian of the exact packet pressure. -/
theorem exactPacketPressure_hessian (hk : k * κ = 1) (p : ℝ × ℝ^3 → ℝ)
    (t : Icc (0 : ℝ) A.T) (x : ℝ^3)
    (hp : Differentiable ℝ (fun y ↦ p (t, y)))
    (hp1 : DifferentiableAt ℝ (∇ (fun y ↦ p (t, y))) x) :
    fderiv ℝ
        (∇
          (fun y ↦ A.exactPacketPressure m hm J support hSupport B residual k I.field p (t, y))) x
            =
      fderiv ℝ (∇ (fun y ↦ p (t, y))) x+
      fderiv ℝ (∇ (A.normalizedPacketPressure m hm J support hSupport B residual k I t))
          (A.ell⁻¹ • x) := by
  rw [show (fun y ↦ A.exactPacketPressure m hm J support hSupport B residual k I.field p (t, y)) =
    addPressure A.ell (fun y ↦ p (t, y))
      (A.normalizedPacketPressure m hm J support hSupport B residual k I t) from
        funext (A.exactPacketPressure_eq_addPressure m hm J support hSupport B residual k I p t)]
  have hq := A.normalizedPacketPressure_smooth m hm J support hSupport B residual k I hk t
  exact addPressure_hessian A.ell A.ell_pos.ne' _ _ hp
    (hq.differentiable (by simp)) x
    hp1
    ((PDE.Analysis.contDiff_top_gradient hq).differentiable (by simp) _)

end Euler.ParentPacketFrames.Parent

namespace Euler.ParentPacketFrames.Parent

open Set Euler.SpatialCutoffs Euler.TransverseFrameCoordinates Euler.AllOrderDriftCorrection
  Euler.PacketTerminalDatum

variable (A : Parent) (H : LowBounds A)
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (m : ℝ^3) (hm : ‖m‖ = 1) (J : U ≃ₗᵢ[ℝ] referencePlane m)
  (support : Set ℝ^3) (hSupport : IsCompact support)
  (τ : ℝ) (hτ : 0 < τ) (hτT : τ < A.T)
  (δ : ℝ) (hδ : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ support) (α : ℝ)
  (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
  (Q : Budget period A.T_pos
    (initializedCorrectionData (A.meanData H) (A.transverseData m hm J support hSupport) rfl
      τ hτ hτT (A.historyOn H m hm J support hSupport τ hτ hτT) δ hδ ξ hs α
      (A.sourceAgreement m hm J support hSupport H) N hN k hk))
  (I : ParticleInverse A)

end Euler.ParentPacketFrames.Parent
