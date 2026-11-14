/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Parent.Data.ScaledBounds
public import Euler.Packets.Parent.Data.ParticleInverse
public import Euler.Packets.Flow.EulerianRegularity
import Euler.Analysis.Smooth.L2.ScalingContinuity

/-!
# Physical L² fields of a packet over a parent

Over a parent with a particle inverse, the Eulerian packet velocity and its pressure force are
smooth L² fields in physical space. The particle inverse and the parent label bound supply the
regularity needed by the reconstruction, and `scaleField` applies the parent scale `ℓ` without
approximation. The two `apply` lemmas write the fields pointwise through the inverse at `ℓ⁻¹ x`, and
the two continuity lemmas show every jet norm is continuous in time.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames

open Set EulerLpTranslation EulerLpTranslation.SmoothL2Field Euler.PacketPhysicalField
  Euler.AllOrderCorrectionData Euler.PacketParentLabelBounds Euler.TransverseFrameCoordinates
  Euler.GraphPressurePotential

namespace ParticleInverse

variable {A : Parent} (I : ParticleInverse A)

/-- The normalized inverse at `ℓ⁻¹ x` is `ℓ⁻¹` times the particle inverse at `x`. -/
private theorem normalized_scaled (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    I.normalized t (A.ell⁻¹ • x)=A.ell⁻¹ • I.field t x := by
  simp only [normalized,Parent.packetInverse,projIcc_of_mem A.T_pos.le t.property,
    smul_smul,mul_inv_cancel₀ A.ell_pos.ne',one_smul]

end ParticleInverse

namespace LabelData

variable {A : Parent} (L : LabelData A) (I : ParticleInverse A)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (m : ℝ^3) (hm : ‖m‖ = 1) (J : U ≃ₗᵢ[ℝ] referencePlane m)
  (support : Set ℝ^3) (hSupport : IsCompact support)
  (P : ℝ) [Fact (0 < P)] (κ : ℝ) (Z : FieldTower P A.T) (k : ℝ)

/-- The physical packet velocity at time `t` as a smooth L² field. -/
def packetVelocityField (t : Icc (0 : ℝ) A.T) : SmoothL2Field ℝ^3 :=
  scaleField A.ell A.ell_pos
    (eulerianSmoothField (A.transverseData m hm J support hSupport) P κ Z k
      (fun s x ↦ A.packetPosition (s,x)) I.normalized A.packetPosition_spatial
      I.normalized_left I.normalized_right I.normalized_continuous
      L.scaledRadius (frameAmplitude L.K) L.scaledRadius_nonneg (frameAmplitude_nonneg L.K)
      A.frame_det L.frame_scaled_bound t)

/-- The physical packet pressure force at time `t` as a smooth L² field. -/
def packetForceField (t : Icc (0 : ℝ) A.T) : SmoothL2Field ℝ^3 :=
  scaleField A.ell A.ell_pos
    (pressureForceSmoothField (A.transverseData m hm J support hSupport) P κ Z k
      (fun s x ↦ A.packetPosition (s,x)) I.normalized A.packetPosition_spatial
      I.normalized_left I.normalized_right I.normalized_continuous
      L.scaledRadius (frameAmplitude L.K) L.scaledRadius_nonneg (frameAmplitude_nonneg L.K)
      A.frame_det L.frame_scaled_bound t)

/-- The packet velocity is `ℓ κ` times the frame applied to the field tower on the cylinder
graph. -/
theorem packetVelocityField_apply (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    (L.packetVelocityField I m hm J support hSupport P κ Z k t).field x =
      A.ell • (κ • A.frame.field t (A.ell⁻¹ • I.field t x)
        (Z.pointField t (cylinderGraph P k m (A.ell⁻¹ • I.field t x)))) := by
  rw [packetVelocityField,scaleField_apply]
  erw [eulerianSmoothField_apply,I.normalized_scaled]
  rfl

/-- The packet force is `ℓ κ` times the adjoint inverse frame applied to the field tower on the
cylinder graph. -/
theorem packetForceField_apply (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    (L.packetForceField I m hm J support hSupport P κ Z k t).field x =
      A.ell • (κ • (A.inverse.field t (A.ell⁻¹ • I.field t x)).adjoint
        (Z.pointField t (cylinderGraph P k m (A.ell⁻¹ • I.field t x)))) := by
  rw [packetForceField,scaleField_apply]
  erw [pressureForceSmoothField_apply,I.normalized_scaled]
  rfl

/-- Every jet of the packet velocity field is continuous in time. -/
theorem packetVelocityField_continuous (n : ℕ) :
    Continuous (fun t ↦ (L.packetVelocityField I m hm J support hSupport P κ Z k t).jetLp n) :=
  continuous_jetLp_scaleField A.ell A.ell_pos A.ell_le_one _
    (eulerianSmoothField_jetLp_continuous (A.transverseData m hm J support hSupport) P κ Z k
      (fun s x ↦ A.packetPosition (s,x)) I.normalized A.packetPosition_spatial
      I.normalized_left I.normalized_right I.normalized_continuous
      L.scaledRadius (frameAmplitude L.K) L.scaledRadius_nonneg (frameAmplitude_nonneg L.K)
      A.frame_det L.frame_scaled_bound) n

/-- Every jet of the packet force field is continuous in time. -/
theorem packetForceField_continuous (n : ℕ) :
    Continuous (fun t ↦ (L.packetForceField I m hm J support hSupport P κ Z k t).jetLp n) :=
  continuous_jetLp_scaleField A.ell A.ell_pos A.ell_le_one _
    (pressureForceSmoothField_jetLp_continuous (A.transverseData m hm J support hSupport) P κ Z k
      (fun s x ↦ A.packetPosition (s,x)) I.normalized A.packetPosition_spatial
      I.normalized_left I.normalized_right I.normalized_continuous
      L.scaledRadius (frameAmplitude L.K) L.scaledRadius_nonneg (frameAmplitude_nonneg L.K)
      A.frame_det L.frame_scaled_bound) n

end LabelData
end Euler.ParentPacketFrames
