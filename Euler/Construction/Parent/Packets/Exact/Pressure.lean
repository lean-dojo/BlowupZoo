/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Parent.Packets.Exact.Euler

/-!
# The pressure force of the exact parent packet

The scalar pressure of the exact packet has a continuous gradient, which `exactPacketForce` writes
out: the parent force plus the `ℓ`-scaled adjoint inverse frame applied to the graph pressure of the
corrected packet, both evaluated through the inverse coordinates. `exactPacketForce_continuous`
shows this force is jointly continuous, and the two gradient identities show it is the pressure
gradient, first for the normalized pressure and then after the spatial rescaling.

## Implementation notes

The four `private local instance` declarations fix the normed structures on `ℝ^3` and its
operators.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames.Parent

open Set Euler.TransverseFrameCoordinates Euler.AllOrderCorrectionData Euler.AllOrderDriftCorrection
  Euler.PacketCorrectionCoefficients Euler.PacketPhysicalTransform Euler.Lagrangian
open scoped ContDiff Gradient

private local instance : NormedAddCommGroup ℝ^3 := inferInstance
private local instance : NormedSpace ℝ ℝ^3 := inferInstance
private local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3) := inferInstance

variable (A : Euler.ParentPacketFrames.Parent)

/-- A force plus the `ℓ`-scaled adjoint inverse frame applied to a continuous field is jointly
continuous. -/
private theorem transformedForce_continuous
    (Y force g : Icc (0 : ℝ) A.T → ℝ^3 → ℝ^3)
    (hY : Continuous (Function.uncurry Y)) (hforce : Continuous (Function.uncurry force))
    (hg : Continuous (Function.uncurry g)) :
    Continuous (fun q : Icc (0 : ℝ) A.T × ℝ^3 ↦ force q.1 q.2 +
      A.ell • (A.inverse.field q.1 (A.ell⁻¹ • Y q.1 q.2)).adjoint
        (g q.1 (A.ell⁻¹ • Y q.1 q.2))) := by fun_prop

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (m : ℝ^3) (hm : ‖m‖ = 1) (J : U ≃ₗᵢ[ℝ] referencePlane m)
  (support : Set ℝ^3) (hSupport : IsCompact support)

variable {P : ℝ} [Fact (0 < P)] {κ : ℝ} {hκ : |κ| ≤ 1}
  {Z R : FieldTower P A.T}
  (B : Budget P A.T_pos (correctionData (A.transverseData m hm J support hSupport) P κ hκ Z R))
  (residual : ApproximationResidual P A.T_pos
      (correctionData (A.transverseData m hm J support hSupport) P κ hκ Z R))

/-- The pressure force of the exact packet: the parent force plus the transported graph pressure. -/
@[expose] def exactPacketForce (k : ℝ) (Y force : Icc (0 : ℝ) A.T → ℝ^3 → ℝ^3)
    (t : Icc (0 : ℝ) A.T) (x : ℝ^3) : ℝ^3 :=
  force t x + A.ell • (A.inverse.field t (A.ell⁻¹ • Y t x)).adjoint
    (((exactPacketOfResidual P B residual)).graphPressure k t (A.ell⁻¹ • Y t x))

/-- The pressure force of the exact packet is jointly continuous. -/
theorem exactPacketForce_continuous (k : ℝ) (Y force : Icc (0 : ℝ) A.T → ℝ^3 → ℝ^3)
    (hY : Continuous (Function.uncurry Y)) (hforce : Continuous (Function.uncurry force)) :
    Continuous
    (Function.uncurry (A.exactPacketForce m hm J support hSupport B residual k Y force)) := by
  exact A.transformedForce_continuous Y force
    ((exactPacketOfResidual P B residual).graphPressure k) hY hforce
    ((exactPacketOfResidual P B residual).graphPressure_joint_continuous k)

variable (k : ℝ) (hk : k * κ = 1) (Y : Icc (0 : ℝ) A.T → ℝ^3 → ℝ^3)
  (hXY : ∀ t x, A.position t (Y t x) = x) (hY : Continuous (Function.uncurry Y))
  (p : ℝ × ℝ^3 → ℝ) (force : Icc (0 : ℝ) A.T → ℝ^3 → ℝ^3)
  (hp : ∀ (t : Icc (0 : ℝ) A.T) x, DifferentiableAt ℝ (fun y ↦ p (t, y)) x)
  (hgradient : ∀ (t : Icc (0 : ℝ) A.T) x, ∇ (fun y ↦ p (t, y)) x = force t x)

include hk hXY hY hp hgradient in
/-- The gradient of the normalized exact pressure is the rescaled parent force plus the
transported graph pressure. -/
private theorem normalizedExactPressure_gradient (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    ∇ (fun y ↦ A.normalizedExactPressure m hm J support hSupport B residual k Y p (t,y)) x =
      A.ell⁻¹ • force t (A.ell • x) +
        (A.inverse.field t (A.packetInverse Y (t,x))).adjoint
          (((exactPacketOfResidual P B residual)).graphPressure k t (A.packetInverse Y (t,x))) := by
  have hs := exact_physicalPressure_smooth (A.transverseData m hm J support hSupport)
    (exactPacketOfResidual P B residual)
    (fun s y ↦ A.packetPosition (s,y)) (fun s y ↦ A.packetInverse Y (s,y))
    (fun s y ↦ A.packetPosition_spatial s y)
    (fun s y ↦ A.packetInverse_right Y hXY (s,y))
    (A.packetInverse_time_continuous Y hY) k hk (A.packetInverse Y) (fun _ _ ↦ rfl) t
  have hg := exact_physicalPressure_gradient (A.transverseData m hm J support hSupport)
    (exactPacketOfResidual P B residual)
    (fun s y ↦ A.packetPosition (s,y)) (fun s y ↦ A.packetInverse Y (s,y))
    (fun s y ↦ A.packetPosition_spatial s y)
    (fun s y ↦ A.packetInverse_right Y hXY (s,y))
    (A.packetInverse_time_continuous Y hY) k hk (A.packetInverse Y) (fun _ _ ↦ rfl) t x
  have hn := Euler.SpatialRescaling.pressure_gradient A.ell⁻¹ (inv_ne_zero A.ell_pos.ne') p (t,x)
    (by simpa only [inv_inv] using hp t (A.ell • x))
  simp only [inv_inv] at hn
  change ∇ (fun y ↦ A.normalizedPressure p (t,y)) x =
    A.ell⁻¹ • ∇ (fun y ↦ p (t,y)) (A.ell • x) at hn
  change ∇ (fun y ↦ A.normalizedPressure p (t,y)+
    physicalPressure (((exactPacketOfResidual P B residual)).rawGraphPotential k)
        (A.packetInverse Y) (t,y)) x=_
  erw [gradient_add _ _ x (A.normalizedPressure_differentiableAt p t x (hp t (A.ell • x)))
    (hs.differentiable (by simp) x),hn,hg,hgradient]
  change A.ell⁻¹ • force t (A.ell • x) + κ •
    (A.inverse.field t (A.packetInverse Y (t,x))).adjoint
      (((exactPacketOfResidual P B residual)).pressure.pointField t
          (Euler.GraphPressurePotential.cylinderGraph P k m (A.packetInverse Y (t,x)))) = _
  apply congrArg (fun z ↦ A.ell⁻¹ • force t (A.ell • x) + z)
  exact ((A.inverse.field t (A.packetInverse Y (t,x))).adjoint.map_smul κ
    ((exactPacketOfResidual P B residual).pressure.pointField t
      (Euler.GraphPressurePotential.cylinderGraph P k m (A.packetInverse Y (t,x))))).symm

include hk hXY hY hp hgradient in
/-- The gradient of the exact packet pressure is the exact packet force. -/
theorem exactPacketPressure_gradient (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    ∇ (fun y ↦ A.exactPacketPressure m hm J support hSupport B residual k Y p (t,y)) x =
      A.exactPacketForce m hm J support hSupport B residual k Y force t x := by
  have hg := Euler.SpatialRescaling.pressure_gradient A.ell A.ell_pos.ne'
    (A.normalizedExactPressure m hm J support hSupport B residual k Y p) (t,x)
    (A.normalizedExactPressure_differentiableAt m hm J support hSupport B residual k hk Y hXY hY p
      hp t
      (A.ell⁻¹ • x))
  change ∇ (fun y ↦ Euler.SpatialRescaling.pressure A.ell
    (A.normalizedExactPressure m hm J support hSupport B residual k Y p) (t,y)) x=_
  rw [hg,A.normalizedExactPressure_gradient m hm J support hSupport B residual k hk Y hXY hY
    p force hp hgradient t (A.ell⁻¹ • x)]
  have hx : A.ell • (A.ell⁻¹ • x)=x := by
    rw [smul_smul,mul_inv_cancel₀ A.ell_pos.ne',one_smul]
  have hy : A.packetInverse Y (t,A.ell⁻¹ • x)=A.ell⁻¹ • Y t x := by
    simp only [packetInverse,projIcc_of_mem A.T_pos.le t.property,hx]
  rw [hx,hy,smul_add,smul_smul,mul_inv_cancel₀ A.ell_pos.ne',one_smul]
  rfl

end Euler.ParentPacketFrames.Parent
