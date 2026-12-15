/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.ProfileVelocityExpansionSource
import BoussinesqBlowup.Boundary.Stream.ProfileStream

/-!
# The near stream of the truncated profile against the profile stream

## Motivation

Near the wall the 3D velocity of the truncated profile is given by a stream function of the
cell and the geometric factors of the cylinder; the Boussinesq profile velocity is given by the
profile stream `ψ̄`. What is the exact formula for the difference of the two velocities near
the origin, with the strain part removed? (step 4 of the Euler outline, the comparison of
Part I, Section 6.4.5; question `bb-euler`)

## The idea

For a rescaled stream `Ψ` of the even extension `ω̄₀'` of the truncated vorticity whose corrected
source `Ω̃ = Ω - ω̄ + a (-Δκ)` is an `X₁` source (`ProfileVelocityExpansionSource.lean`), the
near stream `P = Ψ_M + Ψ₂` of the 3D velocity (`Velocity/RescaledVelocity.lean`) and the profile
stream `ψ̄` satisfy

`P = ψ̄ + m x₀x₁ + Ê` on the closed upper half-plane (`nearStream_eqOn_add`),

with `m = mixedCoefficient Ω̃` and the error stream `Ê = qP(Ω̃) - m x₀x₁ - a κ + Ψ₂`
(`profileStreamError`): `qP(Ω̃) = Ψ_M - ψ̄ + a κ` by uniqueness of half-plane streams
(`quadrantPotential_correctedProfileSource_eqOn`, using `qP(-Δκ) = κ`). The strain difference is
`u_x(Ψ)(0) - c_ω(ω̄) = -m` (`rescaledStrain_sub_strainAtOrigin_eq`), and on `B(0, R₄)` the
strain-free velocity difference `δũ = u(Ψ) - ∇^⊥ψ̄ - d (x₀, -x₁)` is

`δũ₀ = -∂₁Ê w + (c/2) Ê w³ + Φ₁ g + (c/2) w³ (ψ̄ - x₁ ∂₁ψ̄)`, `δũ₁ = ∂₀Ê w + Φ₀ (w - 1)`

(`correctedVelocityDifference_zero_eq`, `correctedVelocityDifference_one_eq`), with
`Φ₁ = ∂₁ψ̄ + m x₀`, `Φ₀ = ∂₀ψ̄ + m x₁`, `w = r^{-1/2}` and the cancellation `g` of Part I (6.48).

## Main results

* `profileStreamError` (definition): the error stream `Ê`.
* `nearStream_eqOn_add`: `P = ψ̄ + m x₀x₁ + Ê` on the closed upper half-plane (all profiles
  with `P.Spec`, all supported rescaled streams whose corrected source is an `X₁` source).
* `quadrantPotential_correctedProfileSource_eqOn`: `qP(Ω̃) = qP(Ω) - ψ̄ + a κ` on the closed
  upper half-plane, with `isHalfPlaneStream_correctionProfile`: `κ` is the half-plane stream of
  `-Δκ` (the same scope).
* `rescaledStrain_sub_strainAtOrigin_eq`: `u_x(Ψ)(0) - c_ω(ω̄) = -m` (the same scope), from
  `IsSource.tendsto_mixedDeriv_quadrantPotential`: `∂₀∂₁qP(Ω) → mixedCoefficient Ω` at the
  origin for an `X₁` source (Part I, Lemma 6.11; all `X₁` sources).
* `correctedVelocityDifference_zero_eq`, `correctedVelocityDifference_one_eq`: the two formulas
  of `δũ` on `B(0, R₄)` (the same scope).
* `contDiffAt_profileStreamError`: `Ê` is `C²` at the points of the open upper half-plane;
  `partialDeriv_mul_coord`: the first derivatives of `x₀x₁`.

## Relations

The corrected source and the coefficient `a` are `correctedProfileSource` and
`profileSourceCorrection` (`ProfileVelocityExpansionSource.lean`). The streams `mainStream` and
`streamCorrection` and the velocity `rescaledVelocity` with its near formula are in the folder
`Velocity`; the cancellation is `wallCancellation` (`ProfileVelocityExpansionFactors.lean`) and
the difference `δũ` is `correctedVelocityDifference` (`NearBounds.lean`).

`ProfileVelocityExpansionHessian.lean` bounds the error stream, and
`exists_isProfileVelocityExpansion_of_isSource` (`ProfileVelocityExpansion.lean`) uses the two
formulas. `CouplingIdentity.lean` uses `IsSource.tendsto_mixedDeriv_quadrantPotential`.

## What stays open

Nothing in this module: it has identities. The bounds of the terms are in
`ProfileVelocityExpansionHessian.lean` and `ProfileVelocityExpansion.lean`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (6.40)-(6.49), Lemma 6.11,
  Section 6.4.5.
-/

@[expose] public noncomputable section

open PDE (partialDeriv_congr_nhds partialDeriv_mul secondPartialDeriv_add)

open PDE (partialDeriv_add partialDeriv_coord secondPartialDeriv_sub)

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow PDE.Common
open PDE (laplacian)
open GreenFunction (quadrantPotential)
open scoped Topology

set_option linter.missingDocs true

/-- **The error stream** `Ê = qP(Ω̃) - m x₀x₁ - a κ + Ψ₂` of the near stream of the truncated
profile, `m = mixedCoefficient Ω̃`. -/
def profileStreamError (P : FrozenProfile) (c : ℝ) (ω Ψ : ℝ^2 → ℝ) (y : ℝ^2) : ℝ :=
  quadrantPotential (correctedProfileSource P c ω Ψ) y -
      mixedCoefficient (correctedProfileSource P c ω Ψ) * (y 0 * y 1) -
    profileSourceCorrection P c * correctionProfile y + streamCorrection c Ψ y

/-- The correction profile is the half-plane stream of `-Δκ`: compactly supported, smooth, odd and
zero on the wall. -/
theorem isHalfPlaneStream_correctionProfile :
    IsHalfPlaneStream (fun x ↦ -laplacian correctionProfile x) correctionProfile where
  contDiffOn := (contDiff_correctionProfile 2).contDiffOn
  poisson _ _ := rfl
  boundary x₁ := by
    simp [correctionProfile, horizontalBoundaryPoint]
  odd x _ := correctionProfile_coordinateReflection x
  growth := by
    have hsupp : HasCompactSupport correctionProfile := by
      unfold correctionProfile
      exact (SobolevSpace.Approximation.radialCutoff_hasCompactSupport (n := 2) one_pos).mul_left
    have hz : correctionProfile =ᶠ[Filter.cocompact (ℝ^2)] fun _ ↦ 0 := by
      have := (hasCompactSupport_iff_eventuallyEq).1 hsupp
      rwa [coclosedCompact_eq_cocompact] at this
    exact ((Asymptotics.isLittleO_zero _ _).congr' (hz.filter_mono inf_le_left).symm
      EventuallyEq.rfl)

variable {P : FrozenProfile} {c M : ℝ} {ω Ψ : ℝ^2 → ℝ}

/-- **The potential of the corrected source**: `qP(Ω̃) = qP(Ω) - ψ̄ + a κ` on the closed upper
half-plane, by uniqueness of half-plane streams. -/
theorem quadrantPotential_correctedProfileSource_eqOn (hP : P.Spec)
    (hsrc : IsSource (correctedProfileSource P c ω Ψ) M)
    (hΩ : IsHalfPlaneStream (mainSource c ω Ψ) (quadrantPotential (mainSource c ω Ψ))) :
    EqOn (quadrantPotential (correctedProfileSource P c ω Ψ))
      (fun x ↦ quadrantPotential (mainSource c ω Ψ) x - P.streamFunction x +
        profileSourceCorrection P c * correctionProfile x) {x | 0 ≤ x 1} := by
  have h := ((hΩ.sub hP.stream).add
    (isHalfPlaneStream_correctionProfile.const_smul (profileSourceCorrection P c))).congr_vorticity
      (ω' := correctedProfileSource P c ω Ψ) fun x _ ↦ by
        simp [correctedProfileSource]
  intro x hx
  have := hsrc.isHalfPlaneStream.eqOn h hx
  simpa using this

/-- **The near stream of the truncated profile**: `P = ψ̄ + m x₀x₁ + Ê` on the closed upper
half-plane. -/
theorem nearStream_eqOn_add (hP : P.Spec) {S : ℝ} (hS : IsSupportedRescaledStream c S ω Ψ)
    (hsrc : IsSource (correctedProfileSource P c ω Ψ) M)
    (hΩ : IsHalfPlaneStream (mainSource c ω Ψ) (quadrantPotential (mainSource c ω Ψ))) :
    EqOn (nearStream c Ψ) (fun x ↦ P.streamFunction x +
      mixedCoefficient (correctedProfileSource P c ω Ψ) * (x 0 * x 1) +
        profileStreamError P c ω Ψ x) {x | 0 ≤ x 1} := by
  intro x hx
  have h1 := mainStream_eqOn_quadrantPotential hS hx
  have h2 := quadrantPotential_correctedProfileSource_eqOn hP hsrc hΩ hx
  simp only at h2
  simp only [nearStream, profileStreamError, h1, h2]
  ring

/-- The first derivatives of `x₀x₁`. -/
theorem partialDeriv_mul_coord (k : Fin 2) (z : ℝ^2) :
    (∂[k] fun y : ℝ^2 ↦ y 0 * y 1) z = if k = 0 then z 1 else z 0 := by
  have h0 : DifferentiableAt ℝ (fun y : ℝ^2 ↦ y 0) z :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt
  have h1 : DifferentiableAt ℝ (fun y : ℝ^2 ↦ y 1) z :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt
  rw [partialDeriv_mul h0 h1, partialDeriv_coord, partialDeriv_coord]
  fin_cases k <;> simp

/-- **The mixed coefficient as a limit** (Part I, Lemma 6.11): for an `X₁` source,
`∂₀∂₁qP(Ω) → mixedCoefficient Ω` at the origin from the open upper half-plane. -/
theorem IsSource.tendsto_mixedDeriv_quadrantPotential {Ω : ℝ^2 → ℝ} (h : IsSource Ω M) :
    Tendsto (∂[0] (∂[1] (quadrantPotential Ω))) (𝓝[upperHalfPlane] 0)
      (𝓝 (mixedCoefficient Ω)) := by
  obtain ⟨C, hC, hE⟩ := exists_hessian_expansion
  have hM := h.nonneg
  have hb : ∀ x ∈ upperHalfPlane, |(∂[0] (∂[1] (quadrantPotential Ω))) x - mixedCoefficient Ω| ≤
      C * M * ‖x‖ ^ 2 := fun x hx ↦ by
    have := (hE h).2 x hx 1 0
    simp only [one_ne_zero, ite_false, mul_one] at this
    exact this.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
  have hlim : Tendsto (fun x : ℝ^2 ↦ C * M * ‖x‖ ^ 2) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
    have : Tendsto (fun x : ℝ^2 ↦ C * M * ‖x‖ ^ 2) (𝓝 0) (𝓝 (C * M * ‖(0 : ℝ^2)‖ ^ 2)) :=
      (continuous_const.mul (continuous_norm.pow 2)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun x hx ↦ by rw [Real.norm_eq_abs]; exact hb x hx) hlim

/-- **The strain difference of the truncated profile**: `u_x(Ψ)(0) - c_ω(ω̄) = -m`,
`m = mixedCoefficient Ω̃`; both sides are interior limits of `-∂₀∂₁` of the streams. -/
theorem rescaledStrain_sub_strainAtOrigin_eq (hP : P.Spec) {S : ℝ}
    (hS : IsSupportedRescaledStream c S ω Ψ)
    (hsrc : IsSource (correctedProfileSource P c ω Ψ) M)
    (hΩ : IsHalfPlaneStream (mainSource c ω Ψ) (quadrantPotential (mainSource c ω Ψ))) :
    rescaledStrain c Ψ - strainAtOrigin P.vorticity =
      -mixedCoefficient (correctedProfileSource P c ω Ψ) := by
  set Ωc := correctedProfileSource P c ω Ψ with hΩc
  set a := profileSourceCorrection P c
  have hc := hS.scale_pos
  have hMs : ContDiff ℝ 2 (mainStream c Ψ) := contDiff_mainStream hc hS.stream.contDiff
  have hκ : ContDiff ℝ 2 correctionProfile := contDiff_correctionProfile 2
  -- `qP(Ω̃) = Ψ_M - ψ̄ + a κ` near the points of the open half-plane
  have hgerm : ∀ x ∈ upperHalfPlane, (∂[0] (∂[1] (quadrantPotential Ωc))) x =
      (∂[0] (∂[1] (mainStream c Ψ))) x - (∂[0] (∂[1] P.streamFunction)) x +
        a * (∂[0] (∂[1] correctionProfile)) x := by
    intro x hx
    have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hx
    have hev : quadrantPotential Ωc =ᶠ[𝓝 x]
        fun y ↦ (mainStream c Ψ y - P.streamFunction y) + a * correctionProfile y :=
      Filter.mem_of_superset hH fun y hy ↦ by
        have h1 := quadrantPotential_correctedProfileSource_eqOn hP hsrc hΩ hy
        have h2 := mainStream_eqOn_quadrantPotential hS hy
        simp only at h1
        change quadrantPotential Ωc y =
          (mainStream c Ψ y - P.streamFunction y) + a * correctionProfile y
        rw [h2]; exact h1
    have hψ : ContDiffAt ℝ 2 P.streamFunction x :=
      (hP.streamFunction_regular.contDiffAt hH).of_le (by norm_num)
    rw [secondPartialDeriv_congr hev, secondPartialDeriv_add 0 1
      (hMs.contDiffAt.sub hψ) (contDiffAt_const.mul hκ.contDiffAt),
      secondPartialDeriv_sub 0 1 hMs.contDiffAt hψ]
    simp only [PDE.partialDeriv_const_mul_fun]
  -- the limits
  have hlim1 : Tendsto (∂[0] (∂[1] (mainStream c Ψ))) (𝓝[upperHalfPlane] 0)
      (𝓝 ((∂[0] (∂[1] (mainStream c Ψ))) 0)) :=
    (((hMs.partialDeriv 1 (k := 1)).partialDeriv 0 (k := 0)).continuous.tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hlim2 : Tendsto (∂[0] (∂[1] P.streamFunction)) (𝓝[upperHalfPlane] 0)
      (𝓝 (-strainAtOrigin P.vorticity)) := by
    have := hP.tendsto_strain
    rwa [hP.strain_eq] at this
  obtain ⟨Cκ, hCκ, hκb⟩ := exists_correctionProfile_near_bounds
  have hlim3 : Tendsto (∂[0] (∂[1] correctionProfile)) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
    have hb : ∀ᶠ x in 𝓝 (0 : ℝ^2), |(∂[0] (∂[1] correctionProfile)) x| ≤ Cκ * ‖x‖ ^ 2 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ^2) (by norm_num : (0 : ℝ) < 2)] with x hx
      exact (hκb x (mem_ball_zero_iff.1 hx).le 1 0).1
    have hl : Tendsto (fun x : ℝ^2 ↦ Cκ * ‖x‖ ^ 2) (𝓝 0) (𝓝 0) := by
      have : Tendsto (fun x : ℝ^2 ↦ Cκ * ‖x‖ ^ 2) (𝓝 0) (𝓝 (Cκ * ‖(0 : ℝ^2)‖ ^ 2)) :=
        (continuous_const.mul (continuous_norm.pow 2)).tendsto 0
      simpa using this
    refine (squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using hb) hl).mono_left
      nhdsWithin_le_nhds
  have hsum := (hlim1.sub hlim2).add (hlim3.const_mul a)
  have hlimq := hsrc.tendsto_mixedDeriv_quadrantPotential
  have hq' : Tendsto (∂[0] (∂[1] (quadrantPotential Ωc))) (𝓝[upperHalfPlane] 0)
      (𝓝 ((∂[0] (∂[1] (mainStream c Ψ))) 0 - -strainAtOrigin P.vorticity + a * 0)) :=
    hsum.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ (hgerm x hx).symm)
  have : (𝓝[upperHalfPlane] (0 : ℝ^2)).NeBot := neBot_upperHalfPlane
  have hm := tendsto_nhds_unique hlimq hq'
  have hstrain : rescaledStrain c Ψ = -(∂[0] (∂[1] Ψ)) 0 :=
    partialDeriv_rescaledVelocity_zero_zero hS.stream
  rw [hm, hstrain, ← mixedDeriv_mainStream_zero hS]
  ring

/-- The error stream is `C²` at the points of the open upper half-plane. -/
theorem contDiffAt_profileStreamError (hsrc : IsSource (correctedProfileSource P c ω Ψ) M)
    {x : ℝ^2} (hx : x ∈ upperHalfPlane) : ContDiffAt ℝ 2 (profileStreamError P c ω Ψ) x := by
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hx
  have hq : ContDiffAt ℝ 2 (quadrantPotential (correctedProfileSource P c ω Ψ)) x :=
    hsrc.isHalfPlaneStream.contDiffOn.contDiffAt hH
  have hp : ContDiffAt ℝ 2 (fun y : ℝ^2 ↦ y 0 * y 1) x :=
    ((EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff.mul
      (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff).contDiffAt
  have hκ : ContDiffAt ℝ 2 correctionProfile x := (contDiff_correctionProfile 2).contDiffAt
  have hΨ₂ : ContDiffAt ℝ 2 (streamCorrection c Ψ) x :=
    (contDiff_streamCorrection c Ψ 2).contDiffAt
  exact ((hq.sub (contDiffAt_const.mul hp)).sub (contDiffAt_const.mul hκ)).add hΨ₂

/-- **The strain-free horizontal velocity difference on `B(0, R₄)`**:
`δũ₀ = -∂₁Ê w + (c/2) Ê w³ + (∂₁ψ̄ + m x₀) g + (c/2) w³ (ψ̄ - x₁ ∂₁ψ̄)`. -/
theorem correctedVelocityDifference_zero_eq (hP : P.Spec) {S : ℝ}
    (hS : IsSupportedRescaledStream c S ω Ψ)
    (hsrc : IsSource (correctedProfileSource P c ω Ψ) M)
    (hΩ : IsHalfPlaneStream (mainSource c ω Ψ) (quadrantPotential (mainSource c ω Ψ)))
    {y : ℝ^2} (hy : y ∈ upperHalfPlane) (hyR : ‖y‖ < cutoffRadius c 4) :
    correctedVelocityDifference P c Ψ 0 y =
      -(∂[1] (profileStreamError P c ω Ψ)) y * inverseFactor c y +
        c / 2 * profileStreamError P c ω Ψ y * inverseFactor c y ^ 3 +
        ((∂[1] P.streamFunction) y + mixedCoefficient (correctedProfileSource P c ω Ψ) * y 0) *
          wallCancellation c y +
        c / 2 * inverseFactor c y ^ 3 *
          (P.streamFunction y - y 1 * (∂[1] P.streamFunction) y) := by
  set m := mixedCoefficient (correctedProfileSource P c ω Ψ)
  set E := profileStreamError P c ω Ψ
  have hc := hS.scale_pos
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy
  have hev : nearStream c Ψ =ᶠ[𝓝 y] fun x ↦ P.streamFunction x + m * (x 0 * x 1) + E x :=
    Filter.mem_of_superset hH fun x hx ↦ nearStream_eqOn_add hP hS hsrc hΩ hx
  have hψ : DifferentiableAt ℝ P.streamFunction y :=
    (hP.streamFunction_regular.contDiffAt hH).differentiableAt (by norm_num)
  have hp : DifferentiableAt ℝ (fun x : ℝ^2 ↦ m * (x 0 * x 1)) y :=
    (differentiableAt_const m).mul
      (((EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt).mul
        (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt)
  have hE : DifferentiableAt ℝ E y :=
    (contDiffAt_profileStreamError hsrc hy).differentiableAt (by norm_num)
  have hd1 : (∂[1] (nearStream c Ψ)) y = (∂[1] P.streamFunction) y + m * y 0 + (∂[1] E) y := by
    rw [partialDeriv_congr_nhds 1 hev,
      partialDeriv_add (f := fun x ↦ P.streamFunction x + m * (x 0 * x 1)) (hψ.add hp) hE,
      partialDeriv_add hψ hp]
    simp only [PDE.partialDeriv_const_mul_fun, partialDeriv_mul_coord]
    simp
  have hu := rescaledVelocity_zero_eq hc hS.stream.contDiff hyR
  have hd := rescaledStrain_sub_strainAtOrigin_eq hP hS hsrc hΩ
  have hP0 := nearStream_eqOn_add hP hS hsrc hΩ (show 0 ≤ y 1 from le_of_lt hy)
  simp only at hP0
  simp only [correctedVelocityDifference, hu, hd1, hP0, hd, planarStreamVelocity, wallCancellation,
    PiLp.toLp_apply, Matrix.cons_val_zero, ite_true]
  ring

/-- **The strain-free vertical velocity difference on `B(0, R₄)`**:
`δũ₁ = ∂₀Ê w + (∂₀ψ̄ + m x₁) (w - 1)`. -/
theorem correctedVelocityDifference_one_eq (hP : P.Spec) {S : ℝ}
    (hS : IsSupportedRescaledStream c S ω Ψ)
    (hsrc : IsSource (correctedProfileSource P c ω Ψ) M)
    (hΩ : IsHalfPlaneStream (mainSource c ω Ψ) (quadrantPotential (mainSource c ω Ψ)))
    {y : ℝ^2} (hy : y ∈ upperHalfPlane) (hyR : ‖y‖ < cutoffRadius c 4) :
    correctedVelocityDifference P c Ψ 1 y =
      (∂[0] (profileStreamError P c ω Ψ)) y * inverseFactor c y +
        ((∂[0] P.streamFunction) y + mixedCoefficient (correctedProfileSource P c ω Ψ) * y 1) *
          (inverseFactor c y - 1) := by
  set m := mixedCoefficient (correctedProfileSource P c ω Ψ)
  set E := profileStreamError P c ω Ψ
  have hc := hS.scale_pos
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy
  have hev : nearStream c Ψ =ᶠ[𝓝 y] fun x ↦ P.streamFunction x + m * (x 0 * x 1) + E x :=
    Filter.mem_of_superset hH fun x hx ↦ nearStream_eqOn_add hP hS hsrc hΩ hx
  have hψ : DifferentiableAt ℝ P.streamFunction y :=
    (hP.streamFunction_regular.contDiffAt hH).differentiableAt (by norm_num)
  have hp : DifferentiableAt ℝ (fun x : ℝ^2 ↦ m * (x 0 * x 1)) y :=
    (differentiableAt_const m).mul
      (((EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt).mul
        (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt)
  have hE : DifferentiableAt ℝ E y :=
    (contDiffAt_profileStreamError hsrc hy).differentiableAt (by norm_num)
  have hd0 : (∂[0] (nearStream c Ψ)) y = (∂[0] P.streamFunction) y + m * y 1 + (∂[0] E) y := by
    rw [partialDeriv_congr_nhds 0 hev,
      partialDeriv_add (f := fun x ↦ P.streamFunction x + m * (x 0 * x 1)) (hψ.add hp) hE,
      partialDeriv_add hψ hp]
    simp only [PDE.partialDeriv_const_mul_fun, partialDeriv_mul_coord]
    simp
  have hv := rescaledVelocity_one_eq hc hS.stream.contDiff hyR
  have hd := rescaledStrain_sub_strainAtOrigin_eq hP hS hsrc hΩ
  simp only [correctedVelocityDifference, hv, hd0, hd, planarStreamVelocity, PiLp.toLp_apply,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, one_ne_zero, ite_false]
  ring

end Euler.BoundaryBlowup
