/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Parent.Geometry.Packet.Guards
import Euler.Amplification

/-!
# Quantitative parameters at a geometric target

A `PhysicalGeometryData` record describes the amplification geometry of one stage up to its target
time. `couplingError` and `tiltError` are the coupling and tilt errors of the next stage, both of
the form `(powers of y and σ) + 3·10⁷ · C_N · error · Θ⁴⁰` with `C_N` the rational neighbor
stability constant, and `compressionScale` is `a/(20 ε t_tar)`. The next coupling and tilt are
positive with relative errors bounded by these quantities (`nextCoupling_error`, `nextTilt_error`),
and the compression margin absorbs a remainder of size at most one (`compression_margin`). These are
the parameter transfer (4.10) and the compression estimate (4.11) of the paper, used in §5.7.
`RenewalAtTarget` states that a new parent frame agrees with the geometry at the target time: same
matrix, ray, velocity and amplitude coefficient. The corresponding scalar consequences (coupling,
`σ`, shear, `ε`, compression at activation) are then derived from these equalities.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.7.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 14 and 17.2.
-/

public section

noncomputable section

namespace Euler.PacketMovingFrame.PhysicalGeometryData

open Set InnerProductSpace

variable {ι : Type*} (G : PhysicalGeometryData ι)

/-- Coupling error using the rational relative-state comparison. -/
@[expose] def couplingError : ℝ := G.y ^ 4 + G.σ ^ 2 * G.y ^ 2 + 8 * G.σ * G.y ^ 3 +
  30000000 * neighborStabilityConstant * G.error * G.Θ ^ 40

/-- Tilt error using the same rational relative-state comparison. -/
@[expose] def tiltError : ℝ :=
  1500 * G.σ + 30000000 * neighborStabilityConstant * G.error * G.Θ ^ 40

/-- A lower bound for the magnitude of the leading compressive term. -/
def compressionScale : ℝ := G.a/(20*G.ε*G.target)

/-- The relative error of the next coupling against `a` is at most the coupling error. -/
private theorem nextCoupling_error : |G.nextCoupling/G.a-1| ≤ G.couplingError := by
  obtain ⟨F,F1,Z,Z1,J⟩ := G.exists_geometry
  exact J.next_frame.1

/-- The relative error of `y⁻² · nextTilt` against one is at most the tilt error. -/
private theorem nextTilt_error : |(G.y⁻¹)^2*G.nextTilt-1| ≤ G.tiltError := by
  obtain ⟨F,F1,Z,Z1,J⟩ := G.exists_geometry
  exact J.next_frame.2

/-- If the tilt error is at most `1/2`, the next tilt is positive. -/
private theorem nextTilt_pos (herror : G.tiltError ≤ 1 / 2) : 0 < G.nextTilt := by
  have h := (abs_le.mp G.nextTilt_error).1
  have hn : 0 < (G.y⁻¹)^2 := sq_pos_of_pos (inv_pos.mpr G.y_pos)
  by_contra hneg
  have hzero := mul_nonpos_of_nonneg_of_nonpos hn.le (le_of_not_gt hneg)
  linarith only [h,herror,hzero]

/-- The geometric smallness guard leaves compression margin for any later center remainder
`e ≤ 1`: `3(G + d) + e` is below the compression scale. -/
theorem compression_margin {e : ℝ} (he : e ≤ 1) :
    3*(G.G+G.d)+e < G.compressionScale := by
  have hbound := G.error_le_one
  have hn : 0 ≤ G.ε*G.Θ*G.G^2 := by positivity [G.epsilon_pos,G.Theta_pos]
  have hd : G.d ≤ 1/16 := by
    unfold error at hbound
    nlinarith only [hbound,hn]
  have hsmall : G.ε*G.Θ*G.G^2 ≤ 1/256 := by
    unfold error at hbound
    nlinarith only [hbound,G.d_nonneg]
  have hg : 3*(G.G+G.d)+1 ≤ 5*G.G^2 := by
    nlinarith only [hd,G.G_lower,sq_nonneg (G.G-1)]
  have hprod := mul_le_mul_of_nonneg_right hg
    (mul_nonneg G.epsilon_pos.le G.Theta_pos.le)
  have htime := mul_le_mul_of_nonneg_left G.target_le_Theta G.epsilon_pos.le
  have hnorm : 0 ≤ 3*(G.G+G.d)+1 := by positivity [G.G_lower,G.d_nonneg]
  have htarget := mul_le_mul_of_nonneg_left htime hnorm
  have hstrong : 3*(G.G+G.d)+1 < G.compressionScale := by
    unfold compressionScale
    apply (lt_div_iff₀ (show 0 < 20*G.ε*G.target by positivity [G.epsilon_pos,G.target_pos])).mpr
    nlinarith only [hprod,htarget,hsmall,G.a_lower]
  linarith only [he,hstrong]

/-- The next compression is at most `-compressionScale + 3(G + d)`. -/
theorem nextCompression_le : G.nextCompression ≤ -G.compressionScale+3*(G.G+G.d) := by
  obtain ⟨F,F1,Z,Z1,J⟩ := G.exists_geometry
  have hm := mul_le_mul_of_nonneg_right G.target_shear_lower G.epsilon_pos.le
  have hd := div_le_div_of_nonneg_right hm
    (show 0 ≤ 10*G.target by positivity [G.target_pos])
  have he : (G.a/(2*G.ε^2)*G.ε)/(10*G.target)=G.compressionScale := by
    unfold compressionScale
    field_simp [G.epsilon_pos.ne',G.target_pos.ne']
    ring
  rw [he] at hd
  have hb := J.compression_bound
  rw [neg_div] at hb
  linarith only [hb,hd]

/-- With the amplitude normalized by `δ`, the target shear equals the child shear `h`. -/
private theorem target_shear_normalization (hδ : 0 < G.δ) :
    (G.amplitude/G.δ)*G.targetSize=G.hchild := by
  obtain ⟨F,F1,Z,Z1,J⟩ := G.exists_geometry
  calc
    _ = (G.amplitude*G.targetSize)/G.δ := by ring
    _ = (G.δ*G.hchild)/G.δ := by rw [J.amplitude_normalization]
    _ = G.hchild := by field_simp

end Euler.PacketMovingFrame.PhysicalGeometryData

namespace Euler.ParentPacketFrames

open Set InnerProductSpace ContinuousLinearMap Euler.PacketMovingFrame Euler.PacketNormalizedPrimary
  Euler.PacketSourceGeometry Euler.TransversePacketProvider

variable {ι : Type*} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {D : Data V} (G : PhysicalGeometryData ι) (P : ParentFrame D G.targetTime)

/-- A parent frame `P` at the target time agrees with the geometry `G`: its matrix, ray and
velocity equal those of `G` at the center and target time, and its coefficient is
`amplitude/δ`. -/
structure RenewalAtTarget : Prop where
  /-- At the target time, the renewed frame matrix equals the geometry matrix at its center. -/
  matrix_eq : P.B G.targetTime=G.M G.center G.targetTime
  /-- At the target time, the renewed phase ray equals the geometry ray at its center. -/
  ray_eq : P.m G.targetTime=G.r G.center G.targetTime
  /-- At the target time, the renewed velocity ray equals the geometry velocity ray at its
  center. -/
  velocity_eq : P.v G.targetTime=G.w G.center G.targetTime
  /-- The renewed coupling coefficient is the geometry amplitude divided by its width δ. -/
  coefficient_eq : P.c=G.amplitude/G.δ

namespace RenewalAtTarget

variable {G P} (J : RenewalAtTarget G P)

include J

/-- The coupling of the renewed frame is the next coupling of the geometry. -/
private theorem a_eq : P.a=G.nextCoupling := by
  simp only [ParentFrame.a,PhysicalGeometryData.nextCoupling,
    J.matrix_eq,J.ray_eq,J.velocity_eq]

/-- The `σ` of the renewed frame is the square root of the next tilt. -/
private theorem sigma_eq : P.sigma=Real.sqrt G.nextTilt := by
  simp only [ParentFrame.sigma,PhysicalGeometryData.nextTilt,
    J.matrix_eq,J.ray_eq,J.velocity_eq]

/-- The shear of the renewed frame is the child shear. -/
theorem shear_eq (hδ : 0 < G.δ) : P.shear=G.hchild := by
  change P.c*(‖P.m G.targetTime‖*‖P.v G.targetTime‖)=G.hchild
  rw [J.coefficient_eq,J.ray_eq,J.velocity_eq]
  exact G.target_shear_normalization hδ

/-- The relative error of the renewed coupling against `a` is at most the coupling error. -/
theorem coupling_error : |P.a/G.a-1| ≤ G.couplingError := by
  rw [J.a_eq]
  exact G.nextCoupling_error

/-- If the tilt error is at most `1/2`, then `σ² = nextTilt`. -/
private theorem sigma_sq (herror : G.tiltError ≤ 1 / 2) : P.sigma^2=G.nextTilt := by
  rw [J.sigma_eq,Real.sq_sqrt (G.nextTilt_pos herror).le]

/-- The relative error of `y⁻² σ²` against one is at most the tilt error. -/
private theorem tilt_error (herror : G.tiltError ≤ 1 / 2) :
    |(G.y⁻¹)^2*P.sigma^2-1| ≤ G.tiltError := by
  rw [J.sigma_sq herror]
  exact G.nextTilt_error

/-- If the tilt error is at most `1/2`, then `1/2 ≤ y⁻² σ² ≤ 3/2`. -/
theorem tilt_interval (herror : G.tiltError ≤ 1 / 2) :
    1/2 ≤ (G.y⁻¹)^2*P.sigma^2 ∧ (G.y⁻¹)^2*P.sigma^2 ≤ 3/2 := by
  have h := abs_le.mp (J.tilt_error herror)
  constructor <;> linarith only [h.1,h.2,herror]

/-- The background compression `⟪B m̂, m̂⟫` of the renewed frame at the target is the next
compression. -/
theorem background_compression_eq :
    ⟪P.B G.targetTime (unit (P.m G.targetTime)),unit (P.m G.targetTime)⟫_ℝ=
      G.nextCompression := by
  rw [J.matrix_eq,J.ray_eq]
  exact real_inner_comm _ _

end RenewalAtTarget
end Euler.ParentPacketFrames
