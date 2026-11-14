/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Parent.Geometry.StateGeometry
public import Euler.Construction.Stage.Child.FieldMatch

/-!
# The increment of a packet child

For the child state built from a correction budget, a graph flow and child labels, the velocity
increment over the old state `S` is the normalized packet velocity read at `ℓ⁻¹ x`, so the two have
the same gradient up to that rescaling (`packetChild_increment_fderiv`). At the fixed center this
means that any bound on the gradient of the normalized packet velocity at the origin is a bound on
the gradient of the increment (`packetChild_center_error`), which is the quantity used by the source
error bound and by the frame renewal. In the paper this is the passage from (3.13) to the shear
(4.14) in the new frame.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.2 and 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2, 2.1, 3.1 and 13.1.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames.SmoothState

open Set Euler.TransverseFrameCoordinates Euler.AllOrderCorrectionData Euler.AllOrderDriftCorrection
  Euler.PacketCorrectionCoefficients Euler.GraphInvariantFlow Euler.CorrectionAssembly
open scoped ContDiff

variable {A : Parent} (S : SmoothState A)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (m : ℝ^3) (hm : ‖m‖ = 1) (J : U ≃ₗᵢ[ℝ] referencePlane m)
  (support : Set ℝ^3) (hSupport : IsCompact support)
  {P : ℝ} [Fact (0 < P)] {κ : ℝ} {hκ : |κ| ≤ 1} {Z R : FieldTower P A.T}
  (B : Budget P A.T_pos (correctionData (A.transverseData m hm J support hSupport) P κ hκ Z R))
  (residual : ApproximationResidual P A.T_pos
    (correctionData (A.transverseData m hm J support hSupport) P κ hκ Z R))
  {raw : Euler.PacketProfileRecursion.VectorField}
  (V : Euler.PacketCylinderField.Field P A.T raw) (hV : Z = V.toFieldTower)
  (symmetry : ParityData P (correctionData (A.transverseData m hm J support hSupport) P κ hκ Z R))
  (G : Euler.PhysicalGraphFlowBounds.Data P A.T) (hG : G.A = B.liftedPacketCoefficient P V)
  (k : ℝ) (hk : k * κ = 1) (hgraph : ∀ t q, graphConstraint k m (G.A.field t q) = 0)
  (nextEll : ℝ) (hnext : 0 < nextEll) (hnext1 : nextEll ≤ 1)
  (labels : LabelData (A.child G k m hgraph nextEll hnext hnext1))

/-- The gradient of the velocity increment of a packet child is the gradient of the normalized
packet velocity at `ℓ⁻¹ x`. -/
private theorem packetChild_increment_fderiv (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    fderiv ℝ (S.velocityIncrement
      (S.packetChild m hm J support hSupport B residual V hV symmetry G hG k hk hgraph
        nextEll hnext hnext1 labels) t) x =
      fderiv ℝ
      (A.normalizedPacketVelocity m hm J support hSupport B residual k S.evolution.inverse t)
        (A.ell⁻¹ • x) := by
  let F := S.packetChild m hm J support hSupport B residual V hV symmetry G hG k hk hgraph
    nextEll hnext hnext1 labels
  have hnew : DifferentiableAt ℝ (fun y ↦ F.evolution.velocity (t,y)) x :=
    (F.evolution.velocity_smooth t).differentiable (by simp) x
  have hold : DifferentiableAt ℝ (fun y ↦ S.evolution.velocity (t,y)) x :=
    (S.evolution.velocity_smooth t).differentiable (by simp) x
  change fderiv ℝ (fun y ↦ F.evolution.velocity (t,y)-S.evolution.velocity (t,y)) x = _
  rw [fderiv_fun_sub hnew hold]
  have he : fderiv ℝ (fun y ↦ F.evolution.velocity (t,y)) x=
      fderiv ℝ (fun y ↦ S.evolution.velocity (t,y)) x+
        fderiv ℝ
          (A.normalizedPacketVelocity m hm J support hSupport B residual k S.evolution.inverse t)
          (A.ell⁻¹ • x) :=
    A.exactPacketVelocity_fderiv m hm J support hSupport B residual k S.evolution.inverse
      S.evolution.velocity t x hold
  rw [he,add_sub_cancel_left]

/-- A bound on the center gradient of the normalized packet velocity is a bound on the center
gradient of the increment. -/
theorem packetChild_center_error (C : Icc (0 : ℝ) A.T → ℝ^3 →L[ℝ] ℝ^3) (error : ℝ)
    (herr : ∀ t, ‖fderiv ℝ
      (A.normalizedPacketVelocity m hm J support hSupport B residual k S.evolution.inverse t) 0 -
        C t‖ ≤ error)
    (t : Icc (0 : ℝ) A.T) :
    ‖fderiv ℝ (S.velocityIncrement
      (S.packetChild m hm J support hSupport B residual V hV symmetry G hG k hk hgraph
        nextEll hnext hnext1 labels) t) 0-C t‖ ≤ error := by
  rw [S.packetChild_increment_fderiv m hm J support hSupport B residual V hV symmetry G hG k hk
    hgraph
    nextEll hnext hnext1 labels t 0,smul_zero]
  exact herr t

end Euler.ParentPacketFrames.SmoothState
