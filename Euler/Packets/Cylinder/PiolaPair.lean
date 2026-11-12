/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Cylinder.Support.Raw

public import Euler.Transverse.Packets.Data.Piola
public import Euler.Packets.Coefficients.Basic

/-!
# The curl corrector as a Piola corrector

For a supported field with zero angle mean, the raw curl corrector of the packet data equals the
periodic Piola corrector of §3.4. The pair `F⁻¹ (κ^p u + κ^(p+1) c)` is then a field witness
whose slices lie in the divergence-free space of the deformation.

## Main definitions

* `packetInverseCoefficient`: the inverse frame `F⁻¹` as a coefficient path.
* `piolaPairRaw`, `piolaPairField`: the Piola pair and its field witness.

## Main results

* `rawCorrector_eq_lifted`: the raw curl corrector is the periodic Piola corrector.
* `piolaPairField_mem`: the slices of the Piola pair are divergence free for the deformation.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

section

noncomputable section

namespace Euler.PacketCylinderField

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.MetricTransport
  Euler.CylinderSmoothOrbit Euler.PacketProfileRecursion Euler.PacketAngularPotential
  Euler.PacketPeriodicPotential Euler.PacketPiola

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Euler.TransversePacketProvider.Data U) {raw : VectorField}
  (G : Field P D.T raw) (t : Icc (0 : ℝ) D.T)

/-- Zero raw angle mean gives zero angle mean of the point field. -/
private theorem rawMean_pointField
    (hm : ∀ x, (∫ θ in (0 : ℝ)..P, raw (t, (x, θ))) = 0) (x : ℝ^3) :
    (∫ θ in (0 : ℝ)..P, pointField P G.path G.orbit t (x, (θ : AddCircle P))) = 0 := by
  convert hm x using 1
  apply intervalIntegral.integral_congr
  intro θ _
  exact (G.raw_eq t x θ).symm

/-- The raw curl corrector equals the periodic Piola corrector. -/
private theorem rawCorrector_eq_lifted
    (hm : ∀ x, (∫ θ in (0 : ℝ)..P, raw (t, (x, θ))) = 0) (x : ℝ^3) (θ : ℝ) :
    D.curlCorrector P raw (t, (x, θ)) =
      Euler.PacketConstructedPiola.corrector P (D.deformationEquiv t) D.m₀
        (pointField P G.path G.orbit t) (x, (θ : AddCircle P)) := by
  let A := pointField P G.path G.orbit t
  let Q := Euler.PacketPeriodicPotential.field P (D.normal.field t) A
  have hAc : Continuous A := smoothField_continuous P A (pointField_smooth P G.path G.orbit t)
  have hAm : ∀ y, (∫ s in (0 : ℝ)..P, A (y, (s : AddCircle P))) = 0 :=
    rawMean_pointField D G t hm
  have hQ : (fun y : LiftTangent ↦ D.rawPotential P raw (t, y)) =
      fun y : LiftTangent ↦ Q (y.1, (y.2 : AddCircle P)) := by
    funext y
    have hraw : (fun s : ℝ ↦ raw (t, (y.1, s))) =
        fun s : ℝ ↦ A (y.1, (s : AddCircle P)) := funext (fun s ↦ G.raw_eq t y.1 s)
    change potential P (D.normal.field (D.clamp t) y.1)
      (fun s : ℝ ↦ raw (t, (y.1, s))) y.2 = _
    rw [Euler.TransversePacketProvider.Data.clamp_coe, hraw]
    have hc := field_cover P (D.normal.field t) A hAc hAm y
    simpa only [Q, coveringMap, coveringPotential, localFieldLift, Prod.fst_zero,
      Prod.snd_zero, zero_add] using hc.symm
  change Core.SpatialCurl.curlLinear
    ((fderiv ℝ (fun y : LiftTangent ↦ D.rawPotential P raw (t, y)) (x, θ)).comp
      ((ContinuousLinearMap.inl ℝ ℝ^3 ℝ).comp (D.FInv.field (D.clamp t) x))) = _
  rw [Euler.TransversePacketProvider.Data.clamp_coe, hQ, coverField_fderiv]
  rfl

end Euler.PacketCylinderField

end

end

section

/-! Every compact high/corrector pair is a member of the closed lifted solenoidal space. -/

noncomputable section

namespace Euler.PacketCylinderField

open Set MeasureTheory Euler.LiftedGradientSpace Euler.MetricTransport Euler.CylinderSmoothOrbit
  Euler.LpCylinderPaths Euler.PacketProfileRecursion Euler.PacketConstructedPiola
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Euler.TransversePacketProvider.Data U)

/-- The inverse frame as a coefficient path. -/
def packetInverseCoefficient : Coefficient D.T
    (fun z ↦ D.FInv.field (D.clamp z.1) z.2.1) where
  path := D.FInv.field
  orbit := D.FInv.translation_contDiff
  raw_eq t _ _ := by rw [Euler.TransversePacketProvider.Data.clamp_coe]

/-- The raw Piola pair `F⁻¹ (κ^p u + κ^(p+1) c)`. -/
@[expose] def piolaPairRaw (κ : ℝ) (raw : VectorField) (p : ℕ) : VectorField := fun z ↦
  D.FInv.field (D.clamp z.1) z.2.1 (κ^p • raw z+κ^(p+1) • D.curlCorrector P raw z)

/-- The Piola pair as a field witness. -/
@[expose] def piolaPairField {raw : VectorField} (G : Field P D.T raw)
    (C : Field P D.T (D.curlCorrector P raw)) (κ : ℝ) (p : ℕ) :
    Field P D.T (piolaPairRaw (P := P) D κ raw p) :=
  (packetInverseCoefficient D).multiply ((G.smul (κ^p)).add (C.smul (κ^(p+1))))

/-- The Piola pair slices are divergence free for the deformation. -/
theorem piolaPairField_mem {raw : VectorField} (G : Field P D.T raw)
    (C : Field P D.T (D.curlCorrector P raw)) (κ : ℝ) (p : ℕ) (t : Icc (0 : ℝ) D.T)
    (Ξ : ℝ^3 → ℝ^3) (hΞ : ContDiff ℝ ∞ Ξ)
    (hF : ∀ x, fderiv ℝ Ξ x = D.F.field t x)
    (hdet : ∀ x, (Euler.PacketPiola.operatorMatrix (D.F.field t x)).det = 1)
    (hs : G.path t ∈ Supported P ℝ^3 D.support D.support_measurable)
    (hm : ∀ x, (∫ θ in (0 : ℝ)..P, raw (t, (x, θ))) = 0)
    (htan : ∀ x θ, inner ℝ (D.normalField (t, (x, θ))) (raw (t, (x, θ))) = 0) :
    (piolaPairField D G C κ p).path t ∈ divergenceFreeSpace P κ D.m₀ := by
  let A := pointField P G.path G.orbit t
  have hA : ∀ x, ContDiff ℝ ∞ (localFieldLift P A x) := pointField_smooth P G.path G.orbit t
  have hAc : HasCompactSupport A := by
    change HasCompactSupport (pointField P G.path G.orbit t)
    rw [pointField_eq_representative]
    exact representative_hasCompactSupport P D.support D.support_measurable D.support_compact
      (G.path t) (path_evaluation_smooth P G.path G.orbit t) hs
  have hAm : ∀ x, (∫ θ in (0 : ℝ)..P, A (x, (θ : AddCircle P))) = 0 :=
    rawMean_pointField D G t hm
  have hN : ContDiff ℝ ∞ (Euler.PacketConstructedPiola.normal (D.deformationEquiv t) D.m₀) :=
    D.normal.smooth t
  have hAt : ∀ z, inner ℝ (Euler.PacketConstructedPiola.normal (D.deformationEquiv t) D.m₀ z.1)
      (A z) = 0 := by
    intro z
    obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective z.2
    have ht := htan z.1 θ
    rw [Euler.TransversePacketProvider.Data.normalField,
      Euler.TransversePacketProvider.Data.clamp_coe, G.raw_eq, hθ] at ht
    exact ht
  let L := pairLp P κ D.m₀ Ξ A hΞ hAc (D.deformationEquiv t) hN D.initialNormal_ne_zero hA hAm p
  have hL : L ∈ divergenceFreeSpace P κ D.m₀ :=
    pairLp_mem P κ D.m₀ Ξ A hΞ hAc (D.deformationEquiv t) hN D.initialNormal_ne_zero hA hAm p
  have hLrep := pairLp_ae P κ D.m₀ Ξ A hΞ hAc (D.deformationEquiv t) hN
    D.initialNormal_ne_zero hA hAm hF hdet hAt p
  let H := piolaPairField D G C κ p
  have he : H.path t = L := by
    apply Lp.ext
    filter_upwards [pointField_ae P H.path H.orbit t, hLrep] with z hp' hl
    obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective z.2
    have hh := H.raw_eq t z.1 θ
    rw [hθ] at hh
    calc
      H.path t z = pointField P H.path H.orbit t z := hp'
      _ = piolaPairRaw (P := P) D κ raw p (t, (z.1, θ)) := hh.symm
      _ = (D.deformationEquiv t z.1).symm
          (κ^p • A z+κ^(p+1) • Euler.PacketConstructedPiola.corrector P
            (D.deformationEquiv t) D.m₀ A z) := by
        change D.FInv.field (D.clamp t) z.1
          (κ^p • raw (t, (z.1, θ))+κ^(p+1) • D.curlCorrector P raw (t, (z.1, θ))) = _
        rw [Euler.TransversePacketProvider.Data.clamp_coe, G.raw_eq,
          rawCorrector_eq_lifted D G t hm, hθ]
        rfl
      _ = L z := hl.symm
  rw [show (piolaPairField D G C κ p).path t = L from he]
  exact hL

end Euler.PacketCylinderField

end

end
