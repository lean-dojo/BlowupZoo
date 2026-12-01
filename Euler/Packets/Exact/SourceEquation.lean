/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Prod

public import Euler.Analysis.Cylinder.Lifted.Exact.JointDifferentiability
public import Euler.Transverse.Packets.Data.Piola

/-!
# The pointwise equation of the exact packet

The exact lifted packet solves the Euler equation transported by the source deformation `F`. That
equation is written pointwise at interior times, using only `F`, its inverse, the prescribed time
derivative `F₁` and the spatial derivative of `F`. A second form reads the derivatives of `F` off
any spacetime extension that agrees with `F` on the time interval.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.PacketPhysicalTransform

open Set Filter ContinuousLinearMap Euler.VolterraConvolution
open scoped Topology

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Euler.TransversePacketProvider.Data U)

/-- At interior times, the time derivative of any spacetime extension of the
deformation is the prescribed `F₁`. -/
private theorem source_frame_time (F : ℝ × ℝ^3 → ℝ^3 →L[ℝ] ℝ^3)
    (hmatch : ∀ s : Icc (0 : ℝ) D.T, ∀ x, F (s, x) = D.F.field s x)
    (t : ℝ) (ht : t ∈ Ioo 0 D.T) (x : ℝ^3)
    (DF : (ℝ × ℝ^3) →L[ℝ] (ℝ^3 →L[ℝ] ℝ^3))
    (hF : HasFDerivAt F DF (t, x)) :
    DF (1, 0) = D.F₁.field ⟨t, ht.1.le, ht.2.le⟩ x := by
  have he : (fun s ↦ F (s, x)) =ᶠ[𝓝 t]
      (fun s ↦ extendPath D.T D.T_pos.le D.F.field s x) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    simpa only [extendPath, projIcc_of_mem D.T_pos.le hs] using hmatch ⟨s, hs⟩ x
  have hf := hF.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have hd := (D.frame_time t ⟨ht.1.le, ht.2.le⟩ x).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  simpa only [extendPath, projIcc_of_mem D.T_pos.le ⟨ht.1.le, ht.2.le⟩] using
    hf.unique (hd.congr_of_eventuallyEq he)

/-- The spatial derivative of any spacetime extension of the deformation is
the spatial derivative of `F`. -/
private theorem source_frame_spatial (F : ℝ × ℝ^3 → ℝ^3 →L[ℝ] ℝ^3)
    (hmatch : ∀ s : Icc (0 : ℝ) D.T, ∀ x, F (s, x) = D.F.field s x)
    (t : Icc (0 : ℝ) D.T) (x v : ℝ^3)
    (DF : (ℝ × ℝ^3) →L[ℝ] (ℝ^3 →L[ℝ] ℝ^3))
    (hF : HasFDerivAt F DF (t, x)) :
    DF (0, v) = fderiv ℝ (D.F.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x v := by
  have hd := hF.comp x (hasFDerivAt_prodMk_right (t : ℝ) x)
  have he : (fun y ↦ F (t, y)) = (D.F.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) :=
    funext (hmatch t)
  change HasFDerivAt (fun y ↦ F (t, y)) (DF.comp (inr ℝ ℝ ℝ^3)) x at hd
  rw [he] at hd
  rw [hd.fderiv]
  rfl

end Euler.PacketPhysicalTransform

namespace Euler.AllOrderDriftCorrection.ExactLiftedPacket

open Set InnerProductSpace ContinuousLinearMap Euler.AllOrderCorrectionData
  Euler.LiftedGradientSpace Euler.PacketCorrectionCoefficients Euler.PacketCoordinates

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Euler.TransversePacketProvider.Data U) {P : ℝ} [Fact (0 < P)]
  {κ : ℝ} {hκ : |κ| ≤ 1} {Z R : FieldTower P D.T}
  {B : Budget P D.T_pos (correctionData D P κ hκ Z R)}
  (S : ExactLiftedPacket P D.T_pos (correctionData D P κ hκ Z R) B)

/-- The exact lifted packet solves the transported Euler equation pointwise
at interior times, written with `F⁻¹`, `F₁` and the spatial derivative of
`F`. -/
private theorem source_equation (t : ℝ) (ht : t ∈ Ioo 0 D.T) (z : LiftTangent) :
    fderiv ℝ S.rawVelocity (t, z) (1, 0) +
      (2 : ℝ) • D.FInv.field ⟨t, ht.1.le, ht.2.le⟩ z.1
        (D.F₁.field ⟨t, ht.1.le, ht.2.le⟩ z.1 (S.rawVelocity (t, z))) +
      fderiv ℝ S.rawVelocity (t, z)
          (0, (κ • S.rawVelocity (t, z), ⟪D.m₀, S.rawVelocity (t, z)⟫_ℝ)) +
      κ • D.FInv.field ⟨t, ht.1.le, ht.2.le⟩ z.1
        (fderiv ℝ (D.F.field ⟨t, ht.1.le, ht.2.le⟩ : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3)
          z.1 (S.rawVelocity (t, z)) (S.rawVelocity (t, z))) +
      D.FInv.field ⟨t, ht.1.le, ht.2.le⟩ z.1
        ((D.FInv.field ⟨t, ht.1.le, ht.2.le⟩ z.1).adjoint (S.rawPressure (t, z))) = 0 := by
  have h := S.raw_normalized_equation t ht z
  simp only [correctionData_linear, correctionData_quadratic, correctionData_metric,
    coveringMap, smul_apply, comp_apply] at h
  have hquad := algebraic_formula D κ S.rawVelocity (t, z)
  simp only [algebraic, rawQuadratic, rawFrame, rawInverse,
      Euler.TransversePacketProvider.Data.clamp,
    projIcc_of_mem D.T_pos.le ⟨ht.1.le, ht.2.le⟩, smul_apply, comp_apply] at hquad
  rw [hquad] at h
  exact h

/-- The same pointwise equation with the derivatives of `F` read off any
spacetime extension of the deformation. -/
theorem source_equation_of_frame (F : ℝ × ℝ^3 → ℝ^3 →L[ℝ] ℝ^3)
    (hmatch : ∀ s : Icc (0 : ℝ) D.T, ∀ x, F (s, x) = D.F.field s x)
    (t : ℝ) (ht : t ∈ Ioo 0 D.T) (z : LiftTangent)
    (DF : (ℝ × ℝ^3) →L[ℝ] (ℝ^3 →L[ℝ] ℝ^3))
    (hF : HasFDerivAt F DF (t, z.1)) :
    fderiv ℝ S.rawVelocity (t, z) (1, 0) +
      (2 : ℝ) • (D.deformationEquiv ⟨t, ht.1.le, ht.2.le⟩ z.1).symm
        (DF (1, 0) (S.rawVelocity (t, z))) +
      fderiv ℝ S.rawVelocity (t, z)
          (0, (κ • S.rawVelocity (t, z), ⟪D.m₀, S.rawVelocity (t, z)⟫_ℝ)) +
      κ • (D.deformationEquiv ⟨t, ht.1.le, ht.2.le⟩ z.1).symm
        (DF (0, S.rawVelocity (t, z)) (S.rawVelocity (t, z))) +
      (D.deformationEquiv ⟨t, ht.1.le, ht.2.le⟩ z.1).symm
        ((D.deformationEquiv ⟨t, ht.1.le, ht.2.le⟩ z.1).symm.toContinuousLinearMap.adjoint
          (S.rawPressure (t, z))) = 0 := by
  rw [Euler.PacketPhysicalTransform.source_frame_time D F hmatch t ht z.1 DF hF,
    Euler.PacketPhysicalTransform.source_frame_spatial D F hmatch
      ⟨t, ht.1.le, ht.2.le⟩ z.1 (S.rawVelocity (t, z)) DF hF]
  exact S.source_equation D t ht z

end Euler.AllOrderDriftCorrection.ExactLiftedPacket
