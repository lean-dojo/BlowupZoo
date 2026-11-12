/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Parent.Evolution.Normalized
public import Euler.Packets.Exact.EulerianField

/-!
# The exact parent packet solves the momentum equation

A parent carries a smooth frame and inverse coordinates `Y` for its flow map. The exact packet adds
to the normalized parent velocity the physical velocity of the corrected packet, read through the
packet frame and the inverse coordinates, and adds the graph potential to the normalized pressure.
`exactPacketVelocity` and `exactPacketPressure` are these fields after the spatial rescaling by the
parent scale `ℓ`. The frame and inverse identities come from the parent construction, and the
momentum residual vanishes on the open time interval. `exactPacketVelocity_eq_corrected` identifies
the exact packet velocity with the corrected packet velocity of the parent. These are the fields
(3.47) and (3.48) of §3.6 of the paper.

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

open Set Filter Euler.TransverseFrameCoordinates Euler.AllOrderCorrectionData
  Euler.AllOrderDriftCorrection Euler.PacketCorrectionCoefficients Euler.PacketPhysicalTransform
  Euler.Lagrangian
open scoped ContDiff Topology

variable (A : Euler.ParentPacketFrames.Parent)

/-- The parent frame at a space-time point, as a field on the closed time interval. -/
@[expose] def packetFrame (q : ℝ × ℝ^3) : ℝ^3 →L[ℝ] ℝ^3 :=
  A.frame.realField A.T A.T_pos.le q.1 q.2

/-- The space-time inverse coordinates of the packet are differentiable on the open time
interval. -/
theorem packetInverseCoordinates_differentiableAt
    (Y : Icc (0 : ℝ) A.T → ℝ^3 → ℝ^3)
    (hXY : ∀ t x, A.position t (Y t x) = x) (hY : Continuous (Function.uncurry Y))
    (t : ℝ) (ht : t ∈ Ioo 0 A.T) (x : ℝ^3) :
    DifferentiableAt ℝ (inverseCoordinates (A.packetInverse Y)) (t,x) :=
  (A.packetInverseLift_contDiffAt_two Y hXY hY t ht x).differentiableAt (by norm_num)

/-- The packet inverse is jointly continuous in time and space. -/
theorem packetInverse_time_continuous
    (Y : Icc (0 : ℝ) A.T → ℝ^3 → ℝ^3) (hY : Continuous (Function.uncurry Y)) :
    Continuous (fun q : Icc (0 : ℝ) A.T × ℝ^3 ↦ A.packetInverse Y (q.1,q.2)) :=
  (A.packetInverse_joint_continuous Y hY).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (m : ℝ^3) (hm : ‖m‖ = 1) (J : U ≃ₗᵢ[ℝ] referencePlane m)
  (support : Set ℝ^3) (hSupport : IsCompact support)

/-- The packet frame agrees with the frame of the transverse data. -/
theorem packetFrame_match (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    A.packetFrame (t,x)=((A.transverseData m hm J support hSupport)).F.field t x :=
  A.frame.realField_apply A.T A.T_pos.le t x

variable {P : ℝ} [Fact (0 < P)] {κ : ℝ} {hκ : |κ| ≤ 1}
  {Z R : FieldTower P A.T}
  (B : Budget P A.T_pos (correctionData (A.transverseData m hm J support hSupport) P κ hκ Z R))
  (residual : ApproximationResidual P A.T_pos
      (correctionData (A.transverseData m hm J support hSupport) P κ hκ Z R))

/-- The normalized parent velocity plus the physical velocity of the corrected packet. -/
@[expose] def normalizedExactVelocity (k : ℝ) (Y : Icc (0 : ℝ) A.T → ℝ^3 → ℝ^3)
    (u : ℝ × ℝ^3 → ℝ^3) (q : ℝ × ℝ^3) : ℝ^3 :=
  A.normalizedVelocity u q +
      physicalVelocity κ k m A.packetFrame ((exactPacketOfResidual P B residual)).rawVelocity
          (A.packetInverse Y) q

/-- The normalized parent pressure plus the graph potential of the corrected packet. -/
@[expose] def normalizedExactPressure (k : ℝ) (Y : Icc (0 : ℝ) A.T → ℝ^3 → ℝ^3)
    (p : ℝ × ℝ^3 → ℝ) (q : ℝ × ℝ^3) : ℝ :=
  A.normalizedPressure p q +
      physicalPressure (((exactPacketOfResidual P B residual)).rawGraphPotential k)
          (A.packetInverse Y) q

/-- The normalized exact velocity rescaled by the parent scale `ℓ`. -/
@[expose] def exactPacketVelocity (k : ℝ) (Y : Icc (0 : ℝ) A.T → ℝ^3 → ℝ^3) (u : ℝ × ℝ^3 → ℝ^3) :
    ℝ × ℝ^3 → ℝ^3 :=
  Euler.SpatialRescaling.velocity A.ell
    (A.normalizedExactVelocity m hm J support hSupport B residual k Y u)

/-- The normalized exact pressure rescaled by the parent scale `ℓ`. -/
@[expose] def exactPacketPressure (k : ℝ) (Y : Icc (0 : ℝ) A.T → ℝ^3 → ℝ^3) (p : ℝ × ℝ^3 → ℝ) :
    ℝ × ℝ^3 → ℝ :=
  Euler.SpatialRescaling.pressure A.ell
    (A.normalizedExactPressure m hm J support hSupport B residual k Y p)

variable (k : ℝ) (hk : k * κ = 1) (Y : Icc (0 : ℝ) A.T → ℝ^3 → ℝ^3)
  (hYX : ∀ t x, Y t (A.position t x) = x)
  (hXY : ∀ t x, A.position t (Y t x) = x) (hY : Continuous (Function.uncurry Y))
  (u : ℝ × ℝ^3 → ℝ^3) (p : ℝ × ℝ^3 → ℝ)
  (hvelocity : ∀ (t : Icc (0 : ℝ) A.T) x, A.velocity.field t x = u (t, A.position t x))
  (hu : ∀ t ∈ Ioo 0 A.T, ∀ x, DifferentiableAt ℝ u (t, x))
  (hp : ∀ (t : Icc (0 : ℝ) A.T) x, DifferentiableAt ℝ (fun y ↦ p (t, y)) x)
  (heuler : ∀ t ∈ Ioo 0 A.T, ∀ x, momentumResidual u p (t, x) = 0)

include hYX hXY hY hu in
/-- The normalized exact velocity is differentiable on the open time interval. -/
theorem normalizedExactVelocity_differentiableAt (t : ℝ) (ht : t ∈ Ioo 0 A.T) (x : ℝ^3) :
    DifferentiableAt ℝ (A.normalizedExactVelocity m hm J support hSupport B residual k Y u)
    (t,x) := by
  let y := A.packetInverse Y (t,x)
  have hy : A.packetPosition (t,y)=x := A.packetInverse_right Y hXY (t,x)
  have hd := exact_source_velocity_differentiableAt (A.transverseData m hm J support hSupport)
    (exactPacketOfResidual P B residual) k A.packetFrame A.packetPosition
    (A.packetInverse Y) t ht y (A.packetInverse_left Y hYX (t,y))
    (A.packetInverseCoordinates_differentiableAt Y hXY hY t ht (A.packetPosition (t,y)))
    (A.packetPosition_contDiffAt_two t ht y) (A.packetPosition_frame_eventually t ht y)
  rw [hy] at hd
  exact (A.normalizedVelocity_differentiableAt u t x (hu t ht (A.ell • x))).add hd

include hXY hY hp hk in
/-- The normalized exact pressure is spatially differentiable at every time. -/
theorem normalizedExactPressure_differentiableAt (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    DifferentiableAt ℝ
      (fun y ↦ A.normalizedExactPressure m hm J support hSupport B residual k Y p (t,y)) x := by
  have hs := exact_physicalPressure_smooth (A.transverseData m hm J support hSupport)
    (exactPacketOfResidual P B residual)
    (fun s y ↦ A.packetPosition (s,y)) (fun s y ↦ A.packetInverse Y (s,y))
    (fun s y ↦ A.packetPosition_spatial s y)
    (fun s y ↦ A.packetInverse_right Y hXY (s,y))
    (A.packetInverse_time_continuous Y hY) k hk (A.packetInverse Y) (fun _ _ ↦ rfl) t
  exact (A.normalizedPressure_differentiableAt p t x (hp t (A.ell • x))).add
    (hs.differentiable (by simp) x)

include hYX hXY hY hvelocity hu hp heuler hk in
/-- The normalized exact fields have zero momentum residual on the open time interval. -/
private theorem normalizedExact_momentum (t : ℝ) (ht : t ∈ Ioo 0 A.T) (x : ℝ^3) :
    momentumResidual (A.normalizedExactVelocity m hm J support hSupport B residual k Y u)
      (A.normalizedExactPressure m hm J support hSupport B residual k Y p) (t,x)=0 := by
  let y := A.packetInverse Y (t,x)
  have hy : A.packetPosition (t,y)=x := A.packetInverse_right Y hXY (t,x)
  have hh := exact_source_momentum (A.transverseData m hm J support hSupport)
    (exactPacketOfResidual P B residual) k hk A.packetFrame (A.normalizedVelocity u)
    (A.normalizedPressure p) A.packetPosition (A.packetInverse Y)
    (A.packetFrame_match m hm J support hSupport) t ht y
    (fun s z ↦ A.packetInverse_left Y hYX (s,z))
    (A.packetInverseCoordinates_differentiableAt Y hXY hY t ht (A.packetPosition (t,y)))
    (A.packetPosition_contDiffAt_two t ht y)
    (A.packetPosition_frame_eventually t ht y)
    (A.packetPosition_velocity_eventually u hvelocity t ht y)
    (A.normalizedVelocity_differentiableAt u t (A.packetPosition (t,y))
      (hu t ht (A.ell • A.packetPosition (t,y))))
    (A.normalizedPressure_differentiableAt p t (A.packetPosition (t,y))
      (hp ⟨t,ht.1.le,ht.2.le⟩ (A.ell • A.packetPosition (t,y))))
    (A.normalizedMomentum_zero u p t (A.packetPosition (t,y))
      (hu t ht (A.ell • A.packetPosition (t,y)))
      (hp ⟨t,ht.1.le,ht.2.le⟩ (A.ell • A.packetPosition (t,y)))
      (heuler t ht (A.ell • A.packetPosition (t,y))))
  rw [hy] at hh
  exact hh

include hYX hXY hY hu in
/-- The exact packet velocity is differentiable on the open time interval. -/
theorem exactPacketVelocity_differentiableAt (t : ℝ) (ht : t ∈ Ioo 0 A.T) (x : ℝ^3) :
    DifferentiableAt ℝ (A.exactPacketVelocity m hm J support hSupport B residual k Y u) (t,x) :=
  (Euler.SpatialRescaling.velocity_hasFDerivAt A.ell
    (A.normalizedExactVelocity m hm J support hSupport B residual k Y u) (t,x)
    (A.normalizedExactVelocity_differentiableAt m hm J support hSupport B residual k Y
      hYX hXY hY u hu t ht (A.ell⁻¹ • x))).differentiableAt

include hYX hXY hY hvelocity hu hp heuler hk in
/-- The exact packet fields have zero momentum residual on the open time interval. -/
theorem exactPacket_momentum (t : ℝ) (ht : t ∈ Ioo 0 A.T) (x : ℝ^3) :
    momentumResidual (A.exactPacketVelocity m hm J support hSupport B residual k Y u)
      (A.exactPacketPressure m hm J support hSupport B residual k Y p) (t,x)=0 := by
  apply Euler.SpatialRescaling.momentumResidual_zero A.ell A.ell_pos.ne'
    (A.normalizedExactVelocity m hm J support hSupport B residual k Y u)
    (A.normalizedExactPressure m hm J support hSupport B residual k Y p) (t,x)
  · exact A.normalizedExactVelocity_differentiableAt m hm J support hSupport B residual k Y
      hYX hXY hY u hu t ht (A.ell⁻¹ • x)
  · exact A.normalizedExactPressure_differentiableAt m hm J support hSupport B residual k hk Y
      hXY hY p hp ⟨t,ht.1.le,ht.2.le⟩ (A.ell⁻¹ • x)
  · exact A.normalizedExact_momentum m hm J support hSupport B residual k hk Y
      hYX hXY hY u p hvelocity hu hp heuler t ht (A.ell⁻¹ • x)

/-- The exact packet velocity equals the corrected packet velocity of the parent. -/
theorem exactPacketVelocity_eq_corrected (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    A.exactPacketVelocity m hm J support hSupport B residual k Y u (t,x) =
      A.correctedPacketVelocity B k Y (fun s y ↦ u (s,y)) t x := by
  change Euler.SpatialRescaling.velocity A.ell
    (fun q ↦ A.normalizedVelocity u q + physicalVelocity κ k m A.packetFrame
      (exactPacketOfResidual P B residual).rawVelocity (A.packetInverse Y) q) (t,x)=_
  rw [A.normalizedVelocity_add_restore]
  exact (A.correctedPacketVelocity_eq_physical B k Y (fun s y ↦ u (s,y)) t x).symm

end Euler.ParentPacketFrames.Parent
