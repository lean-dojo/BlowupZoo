/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.CoordinateSystems.Spherical.QuadrantIntegration
public import PDE.CoordinateSystems.Spherical.AxisymmetricField
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrals of functions known through a profile in the radius and the polar angle

## Motivation

A function on `ℝ^3` is often known only off the symmetry axis, as a profile `D r θ` of the radius
and the polar angle: the integrand of a weak form in spherical components is the main example.
How does its integral over `ℝ^3`, or over a ball, become an integral of `D` over a quarter of the
meridian half plane?

## The idea

Off the axis the function agrees with `x ↦ D ‖x‖ (polarAngle x)`, and the axis is a null set. This
second function is invariant under the rotations about the axis at every point, so its integral
is `2π` times the integral over the half plane `(r, θ)` with the weight `r² sin θ`. If `D` is even
under `θ ↦ π - θ`, the two halves of the polar interval contribute the same, and the factor is
`4π` on `θ ∈ [0, π/2]`. With `r = κ tan β` the weight `r² dr` becomes
`κ³ (sin β / cos² β)² dβ`. Nothing is assumed about the function on the axis, and nothing about
the regularity of `D`.

## Main results

* `integral_eq_quadrant_of_profile` (all integrable `f` with a profile even in `θ`):
  `∫ f = 4π ∫₀^∞ ∫₀^{π/2} D r θ r² sin θ dθ dr`.
* `setIntegral_ball_eq_quadrant_of_profile` (all `f` integrable on `B(0, R)` with such a profile
  for `r < R`): `∫_{B(0, R)} f = 4π ∫₀^R ∫₀^{π/2} D r θ r² sin θ dθ dr`.
* `setIntegral_ball_mul_eq_quadrant_of_profile` (the same on `B(0, κR)`, `κ > 0`, `R ≥ 0`):
  `∫_{B(0, κR)} f = 4π κ³ ∫₀^R ∫₀^{π/2} D (κ r) θ r² sin θ dθ dr`.
* `integral_eq_compactified_quadrant_of_profile` (all integrable `f` with such a profile, all
  `κ > 0`): `∫ f = 4π κ³ ∫₀^{π/2} ∫₀^{π/2} (sin β / cos² β)² D (κ tan β) θ sin θ dθ dβ`.
* `isInvariantUnderAxisRotation_axisymmetricFunction`,
  `axisymmetricFunction_equatorialReflection`, `ae_eq_axisymmetricFunction` (all profiles): the
  function `axisymmetricFunction D` is rotation invariant, it is reflection even when `D` is even
  in `θ`, and it agrees almost everywhere with every function that has the profile `D` off the
  axis.

## Relations

Uses `integral_volume_of_axisymmetric` and `setIntegral_ball_of_axisymmetric`
(`AxisymmetricIntegration`), `intervalIntegral_mul_sin_eq_two_mul_of_symm` and
`integral_eq_quadrant_of_axisymmetric_even` (`QuadrantIntegration`), `eqOn_axisymmetricFunction`
and `axisymmetricFunction_point` (`AxisymmetricField`), `volume_symmetryAxis`.

`integral_eq_compactified_quadrant_of_profile` strengthens
`integral_eq_quadrant_of_compactified` (`CompactifiedQuadrant`): that theorem asks for a profile
that is continuous on the whole plane, this one asks for no continuity. The two formulas of
`QuadrantIntegration` for functions that are rotation invariant at every point are the case of a
function that is its own profile. The weak forms of
`NavierStokes.Nonuniqueness.Exact.Construction.WeakForms` use the four formulas.

## What stays open

The iterated integrals are not rewritten as integrals over the product of the two intervals; that
needs integrability on the product, which is not derived here from integrability on `ℝ^3`.
-/

@[expose] public noncomputable section

namespace PDE.CoordinateSystems.Spherical

open MeasureTheory Set Metric Real

/-! ### The function of a profile -/

/-- The function `x ↦ D ‖x‖ (polarAngle x)` is invariant under the rotations about the axis, at
every point, the axis included. -/
theorem isInvariantUnderAxisRotation_axisymmetricFunction {G : Type*} (D : ℝ → ℝ → G) :
    IsInvariantUnderAxisRotation (axisymmetricFunction D) := by
  intro φ x
  simp only [axisymmetricFunction, polarAngle_axisRotation]
  rw [show ‖axisRotation φ x‖ = ‖x‖ from (axialRotation φ).norm_map x]

/-- If the profile `D` is even under `θ ↦ π - θ`, the function `x ↦ D ‖x‖ (polarAngle x)` is
even under the equatorial reflection. -/
theorem axisymmetricFunction_equatorialReflection {G : Type*} {D : ℝ → ℝ → G}
    (hsym : ∀ r θ, D r (π - θ) = D r θ) (x : ℝ^3) :
    axisymmetricFunction D (equatorialReflection x) = axisymmetricFunction D x := by
  simp only [axisymmetricFunction, polarAngle_equatorialReflection,
    LinearIsometryEquiv.norm_map, hsym]

/-- A function with the profile `D` at every spherical point off the axis agrees almost
everywhere with `x ↦ D ‖x‖ (polarAngle x)`: the axis is a null set. -/
theorem ae_eq_axisymmetricFunction {G : Type*} {f : ℝ^3 → G} {D : ℝ → ℝ → G}
    (hD : ∀ r θ φ, 0 < r → θ ∈ Ioo 0 π → f (point r θ φ) = D r θ) :
    f =ᵐ[volume] axisymmetricFunction D := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp volume_symmetryAxis] with x hx
  exact eqOn_axisymmetricFunction hD hx

/-- **The fold on a meridian for a profile.** For a profile `D` even under `θ ↦ π - θ` and a
radius `r > 0`, the polar integral of `x ↦ D ‖x‖ (polarAngle x)` against `r² sin θ` over
`[0, π]` is twice the integral of `D r θ r² sin θ` over `[0, π/2]`. -/
theorem intervalIntegral_axisymmetricFunction_point {D : ℝ → ℝ → ℝ}
    (hsym : ∀ r θ, D r (π - θ) = D r θ) {r : ℝ} (hr : 0 < r) :
    ∫ θ in (0 : ℝ)..π, axisymmetricFunction D (point r θ 0) * r ^ 2 * sin θ =
      2 * ∫ θ in (0 : ℝ)..(π / 2), D r θ * r ^ 2 * sin θ := by
  rw [← intervalIntegral_mul_sin_eq_two_mul_of_symm (fun θ ↦ D r θ * r ^ 2)
    fun θ ↦ by simp only [hsym]]
  refine intervalIntegral_congr_Ioo pi_pos.le fun θ hθ ↦ ?_
  rw [axisymmetricFunction_point D hr (Ioo_subset_Icc_self hθ) 0]

/-! ### The whole space -/

/-- **The integral over `ℝ^3` from a profile, in the radius and the polar angle.** Let `f` be
integrable on `ℝ^3` and suppose that at every spherical point off the axis `f` has the value
`D r θ`, with `D` even under `θ ↦ π - θ`. Then

`∫ f = 4π ∫₀^∞ ∫₀^{π/2} D r θ r² sin θ dθ dr`.

Off the axis `f` is the rotation invariant function `x ↦ D ‖x‖ (polarAngle x)`, and the axis is a
null set. The azimuth gives `2π` and the fold at the equator gives `2`. -/
theorem integral_eq_quadrant_of_profile {f : ℝ^3 → ℝ} {D : ℝ → ℝ → ℝ} (hf : Integrable f)
    (hD : ∀ r θ φ, 0 < r → θ ∈ Ioo 0 π → f (point r θ φ) = D r θ)
    (hsym : ∀ r θ, D r (π - θ) = D r θ) :
    ∫ x, f x = 4 * π * ∫ r in Ioi (0 : ℝ), ∫ θ in (0 : ℝ)..(π / 2), D r θ * r ^ 2 * sin θ := by
  have hae := ae_eq_axisymmetricFunction hD
  have hinner : ∀ r ∈ Ioi (0 : ℝ),
      ∫ θ in (0 : ℝ)..π, axisymmetricFunction D (point r θ 0) * r ^ 2 * sin θ =
        2 * ∫ θ in (0 : ℝ)..(π / 2), D r θ * r ^ 2 * sin θ := fun r hr ↦
    intervalIntegral_axisymmetricFunction_point hsym hr
  rw [integral_congr_ae hae,
    integral_volume_of_axisymmetric (isInvariantUnderAxisRotation_axisymmetricFunction D)
      (hf.congr hae),
    setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul]
  ring

/-- **The integral over `ℝ^3` from a profile, in the compactified radius.** In the setting of
`integral_eq_quadrant_of_profile`, for every `κ > 0`,

`∫ f = 4π κ³ ∫₀^{π/2} ∫₀^{π/2} (sin β / cos² β)² D (κ tan β) θ sin θ dθ dβ`.

This is `integral_eq_quadrant_of_axisymmetric_even` for the function
`x ↦ D ‖x‖ (polarAngle x)`. No continuity of `D` is assumed. -/
theorem integral_eq_compactified_quadrant_of_profile {f : ℝ^3 → ℝ} {D : ℝ → ℝ → ℝ} {κ : ℝ}
    (hκ : 0 < κ) (hf : Integrable f)
    (hD : ∀ r θ φ, 0 < r → θ ∈ Ioo 0 π → f (point r θ φ) = D r θ)
    (hsym : ∀ r θ, D r (π - θ) = D r θ) :
    ∫ x, f x = 4 * π * κ ^ 3 * ∫ β in (0 : ℝ)..(π / 2), ∫ θ in (0 : ℝ)..(π / 2),
      (sin β / cos β ^ 2) ^ 2 * D (κ * tan β) θ * sin θ := by
  have hae := ae_eq_axisymmetricFunction hD
  rw [integral_congr_ae hae,
    integral_eq_quadrant_of_axisymmetric_even hκ
      (isInvariantUnderAxisRotation_axisymmetricFunction D)
      (axisymmetricFunction_equatorialReflection hsym) (hf.congr hae)]
  congr 1
  refine intervalIntegral_congr_Ioo (by positivity) fun β hβ ↦
    intervalIntegral_congr_Ioo (by positivity) fun θ hθ ↦ ?_
  rw [axisymmetricFunction_point D (mul_tan_pos hκ hβ)
    ⟨hθ.1.le, hθ.2.le.trans (by linarith [pi_pos])⟩ 0]

/-! ### Balls -/

/-- **The integral over a ball from a profile.** Let `f` be integrable on `B(0, R)` and suppose
that at every spherical point off the axis of radius `r < R` the function has the value `D r θ`,
with `D` even under `θ ↦ π - θ`. Then

`∫_{B(0, R)} f = 4π ∫₀^R ∫₀^{π/2} D r θ r² sin θ dθ dr`. -/
theorem setIntegral_ball_eq_quadrant_of_profile {f : ℝ^3 → ℝ} {D : ℝ → ℝ → ℝ} {R : ℝ}
    (hf : IntegrableOn f (ball 0 R))
    (hD : ∀ r θ φ, 0 < r → r < R → θ ∈ Ioo 0 π → f (point r θ φ) = D r θ)
    (hsym : ∀ r θ, D r (π - θ) = D r θ) :
    ∫ x in ball (0 : ℝ^3) R, f x =
      4 * π * ∫ r in Ioo (0 : ℝ) R, ∫ θ in (0 : ℝ)..(π / 2), D r θ * r ^ 2 * sin θ := by
  -- on the ball and off the axis, `f` is the function of the profile
  have hae : f =ᵐ[volume.restrict (ball (0 : ℝ^3) R)] axisymmetricFunction D := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp volume_symmetryAxis)] with x hx hax
    have hx0 := ne_zero_of_notMem_symmetryAxis hax
    rw [← point_norm_polarAngle_azimuthalAngle hx0, hD _ _ _ (norm_pos_iff.mpr hx0)
      (mem_ball_zero_iff.mp hx) (polarAngle_mem_Ioo hax), point_norm_polarAngle_azimuthalAngle hx0]
    rfl
  have hinner : ∀ r ∈ Ioo (0 : ℝ) R,
      ∫ θ in (0 : ℝ)..π, axisymmetricFunction D (point r θ 0) * r ^ 2 * sin θ =
        2 * ∫ θ in (0 : ℝ)..(π / 2), D r θ * r ^ 2 * sin θ := fun r hr ↦
    intervalIntegral_axisymmetricFunction_point hsym hr.1
  rw [integral_congr_ae hae,
    setIntegral_ball_of_axisymmetric (isInvariantUnderAxisRotation_axisymmetricFunction D)
      (Integrable.congr hf hae),
    setIntegral_congr_fun measurableSet_Ioo hinner, integral_const_mul]
  ring

/-- **The integral over a dilated ball from a profile.** Let `κ > 0` and `R ≥ 0`, let `f` be
integrable on `B(0, κR)` and suppose that at every spherical point off the axis of radius below
`κR` the function has the value `D r θ`, with `D` even under `θ ↦ π - θ`. Then, with the radius
written as `κ r`,

`∫_{B(0, κR)} f = 4π κ³ ∫₀^R ∫₀^{π/2} D (κ r) θ r² sin θ dθ dr`.

This is `setIntegral_ball_eq_quadrant_of_profile` followed by the substitution `ρ = κ r`, which
turns `ρ² dρ` into `κ³ r² dr`. -/
theorem setIntegral_ball_mul_eq_quadrant_of_profile {f : ℝ^3 → ℝ} {D : ℝ → ℝ → ℝ} {κ R : ℝ}
    (hκ : 0 < κ) (hR : 0 ≤ R) (hf : IntegrableOn f (ball 0 (κ * R)))
    (hD : ∀ r θ φ, 0 < r → r < κ * R → θ ∈ Ioo 0 π → f (point r θ φ) = D r θ)
    (hsym : ∀ r θ, D r (π - θ) = D r θ) :
    ∫ x in ball (0 : ℝ^3) (κ * R), f x = 4 * π * κ ^ 3 *
      ∫ r in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..(π / 2), D (κ * r) θ * r ^ 2 * sin θ := by
  -- the factor `κ²` of `(κ r)²` leaves the polar integral
  have hscale : ∀ r : ℝ, ∫ θ in (0 : ℝ)..(π / 2), D (κ * r) θ * (κ * r) ^ 2 * sin θ =
      κ ^ 2 * ∫ θ in (0 : ℝ)..(π / 2), D (κ * r) θ * r ^ 2 * sin θ := fun r ↦ by
    rw [← intervalIntegral.integral_const_mul (κ ^ 2)]
    exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  have hsub := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := R)
    (f := fun ρ ↦ ∫ θ in (0 : ℝ)..(π / 2), D ρ θ * ρ ^ 2 * sin θ) (c := κ)
  rw [mul_zero] at hsub
  rw [setIntegral_ball_eq_quadrant_of_profile hf hD hsym, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (mul_nonneg hκ.le hR), ← hsub]
  simp only [hscale]
  rw [intervalIntegral.integral_const_mul]
  ring

end PDE.CoordinateSystems.Spherical
