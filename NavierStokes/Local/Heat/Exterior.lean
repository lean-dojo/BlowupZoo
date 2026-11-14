/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Mean.Gauge.Potential.Tail

/-!
# The axial part of the slow-base potential

In Step 4 of Proposition 9.9 (Section 9.5) the Stokes streamfunctions of the
slow base vanish in the common exterior `X ≥ Xext`, because the leading
profile and each coefficient have zero total axial moment. There the
anchored potential is therefore purely axial, and its axial projection has
the same spatial curl as the slow base. The axial projection keeps
smoothness and one-sided extensions, and its curl is computed as an
angular field.

## Main definitions

* `axialPart`: the axial projection of a potential.
* `axialCurlCoefficient`: the angular coefficient of its curl.

## Main results

* `finalPotential_eq_axialPart`: in the exterior the potential equals its axial part.
* `axialPart_finalPotential_curl`: the curl of the axial part.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 9.9, Step 4: the base streamfunctions vanish in the common exterior.
-/

noncomputable section

namespace NavierStokes.LocalHeatExterior

open Set Filter ProblemStatement
open scoped Topology ContDiff

/-- Projection of a potential onto its axial component. -/
noncomputable def axialPart (A : VelocityField) : VelocityField :=
  fun w ↦ A w 2 • coordinateVector 2

/-- The axial projection of a smooth potential is smooth. -/
theorem axialPart_smooth {A : VelocityField} {S : Set SpaceTime}
    (hA : ContDiffOn ℝ ∞ A S) : ContDiffOn ℝ ∞ (axialPart A) S := by
  exact ((AxisymmetricFields.projection 2).contDiff.comp_contDiffOn hA).smul_const
    (coordinateVector 2)

/-- The axial projection keeps one-sided extensions away from the singular point. -/
theorem axialPart_awayExtensions {A : VelocityField}
    (hA : JointResidualLimits.AwayExtensions A) :
    JointResidualLimits.AwayExtensions (axialPart A) := by
  intro x hx
  obtain ⟨e⟩ := hA x hx
  refine ⟨{
    value := axialPart e.value
    domain := e.domain
    isOpen := e.isOpen
    mem := e.mem
    smooth := axialPart_smooth e.smooth
    agrees := ?_ }⟩
  intro w hw
  exact congrArg (fun u : ℝ^3 ↦ u 2 • coordinateVector 2) (e.agrees hw)

/-- The axial projection of an axisymmetric potential with profiles `H` and `K` drops the `H` part.
-/
private theorem axialPart_potential (H K : AxisymmetricFields.Profile) :
    axialPart (AxisymmetricFields.potential H K) = AxisymmetricFields.potential (fun _ ↦ 0) K := by
  ext w i
  fin_cases i <;> simp [axialPart, AxisymmetricFields.potential, coordinateVector]

/-- The curl of a purely axial axisymmetric potential is an angular field with coefficient `-∂_s K`.
-/
private theorem axialPotential_curl (K : AxisymmetricFields.Profile) {w : SpaceTime}
    (hK : DifferentiableAt ℝ K (AxisymmetricFields.profilePoint w.1 w.2)) :
    SpatialCurl.spatialCurl (AxisymmetricFields.potential (fun _ ↦ 0) K) w =
      (-AxisymmetricFields.partialS K (AxisymmetricFields.profilePoint w.1 w.2)) •
        BaseResidual.angularVector w := by
  change AxisymmetricFields.velocity (fun _ ↦ 0) K w = _
  ext i
  fin_cases i
  · change AxisymmetricFields.velocity (fun _ ↦ 0) K (w.1, w.2) 0 = _
    rw [AxisymmetricFields.velocity_zero (fun _ ↦ 0) K w.1 w.2 (differentiableAt_const 0) hK]
    simp [AxisymmetricFields.partialZ, BaseResidual.angularVector, coordinateVector]
    ring
  · change AxisymmetricFields.velocity (fun _ ↦ 0) K (w.1, w.2) 1 = _
    rw [AxisymmetricFields.velocity_one (fun _ ↦ 0) K w.1 w.2 (differentiableAt_const 0) hK]
    simp [AxisymmetricFields.partialZ, BaseResidual.angularVector, coordinateVector]
    ring
  · change AxisymmetricFields.velocity (fun _ ↦ 0) K (w.1, w.2) 2 = _
    rw [AxisymmetricFields.velocity_two (fun _ ↦ 0) K w.1 w.2 (differentiableAt_const 0) hK]
    simp [AxisymmetricFields.partialS, BaseResidual.angularVector, coordinateVector]

section Base

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
    (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
    (v : ModulatedProfileAssembly.Witness ld)

/-- The angular coefficient of the curl of the axial projection. -/
noncomputable def axialCurlCoefficient (upper : ℝ) (B : ℕ) : AxisymmetricFields.Profile :=
  fun p ↦ -AxisymmetricFields.partialS
    (TailGaugePotential.gaugedSwirl (AnnularSlowBase.scales H v upper B) F.data.h
      W.axis.normalization (AnnularSlowBase.coefficients H v)) p

/-- Before time `1`, the curl of the axial projection of the final potential is the angular field of
`axialCurlCoefficient`. -/
theorem axialPart_finalPotential_curl_angular (upper : ℝ) (B : ℕ) {w : SpaceTime}
    (ht : w.1 < 1) :
    SpatialCurl.spatialCurl
        (axialPart (TailGaugePotential.entranceAlignedPotential H v upper B)) w =
      axialCurlCoefficient H v upper B (AxisymmetricFields.profilePoint w.1 w.2) •
        BaseResidual.angularVector w := by
  unfold TailGaugePotential.entranceAlignedPotential TailGaugePotential.potential
  rw [axialPart_potential]
  exact axialPotential_curl _
    ((TailGaugePotential.gaugedSwirl_smoothAt (AnnularSlowBase.scales_strictMono H v upper B)
      F.data.h_pos F.data.h_lt_half (AnnularSlowBase.coefficients_smooth H v) ht).differentiableAt
      (by simp))

/-- In the Cartesian exterior the final potential equals its axial projection. -/
theorem finalPotential_eq_axialPart (upper : ℝ) (B : ℕ) {w : SpaceTime}
    (hw : w ∈ BaseExterior.cartesianExterior F.data.h (BaseExterior.nominalExteriorRadius W)) :
    TailGaugePotential.entranceAlignedPotential H v upper B w =
      axialPart (TailGaugePotential.entranceAlignedPotential H v upper B) w := by
  have hext := ModulatedExterior.realized_exterior_coefficients W v.profiles v.finiteModification
    (AnnularSlowBase.realizesScheme H v) (EntranceAlignedBase.modulated_base_eq H v)
    (EntranceAlignedBase.modulated_outer H v)
  have hzero := BaseExterior.exterior_stream_zero
    (a := AnnularSlowBase.scales H v upper B) (C := W.axis.normalization)
    (p := AxisymmetricFields.profilePoint w.1 w.2)
    F.data.h_pos F.data.h_lt_half (BaseExterior.nominalExteriorRadius_pos W).le hext hw
  have he : TailGaugePotential.entranceAlignedPotential H v upper B w =
      TailGaugePotential.gaugedSwirl (AnnularSlowBase.scales H v upper B) F.data.h
        W.axis.normalization (AnnularSlowBase.coefficients H v)
        (AxisymmetricFields.profilePoint w.1 w.2) • coordinateVector 2 := by
    simp only [TailGaugePotential.entranceAlignedPotential, TailGaugePotential.potential,
      AxisymmetricFields.potential, hzero, mul_zero, zero_smul, zero_add]
  unfold axialPart
  rw [he]
  simp [coordinateVector]

/-- In the Cartesian exterior the axial projection agrees with the final potential near the point.
-/
private theorem axialPart_finalPotential_germ (upper : ℝ) (B : ℕ) {w : SpaceTime}
    (hw : w ∈ BaseExterior.cartesianExterior F.data.h (BaseExterior.nominalExteriorRadius W)) :
    axialPart (TailGaugePotential.entranceAlignedPotential H v upper B) =ᶠ[𝓝 w]
      TailGaugePotential.entranceAlignedPotential H v upper B := by
  filter_upwards [(BaseExterior.cartesianExterior_isOpen F.data.h_pos F.data.h_lt_half
    (BaseExterior.nominalExteriorRadius W)).mem_nhds hw] with y hy
  exact (finalPotential_eq_axialPart H v upper B hy).symm

/-- In the Cartesian exterior the curl of the axial projection is the slow-base velocity. -/
theorem axialPart_finalPotential_curl (upper : ℝ) (B : ℕ) {w : SpaceTime}
    (hw : w ∈ BaseExterior.cartesianExterior F.data.h (BaseExterior.nominalExteriorRadius W)) :
    SpatialCurl.spatialCurl
        (axialPart (TailGaugePotential.entranceAlignedPotential H v upper B)) w =
      AnnularSlowBase.velocity H v upper B w := by
  rw [(SpatialCurl.spatialCurl_eventuallyEq
    (axialPart_finalPotential_germ H v upper B hw)).self_of_nhds]
  exact TailGaugePotential.entranceAlignedPotential_sameCurl H v upper B hw.1

end Base

end NavierStokes.LocalHeatExterior
