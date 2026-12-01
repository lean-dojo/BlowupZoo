/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.CoordinateSystems.Spherical.CompactifiedQuadrant
public import PDE.CoordinateSystems.Spherical.FrameIntegration
public import PDE.CoordinateSystems.Spherical.Symmetry
public import PDE.CoordinateSystems.RadialCompactification

/-!
# Integrals of axisymmetric functions over a quadrant of the meridian

## Motivation

How does the integral over `ℝ^3`, or over a ball, of the pairing of two axisymmetric fields of
one parity sector reduce to an integral over the quadrant `[0, π/2]²` of the meridian?

## The idea

Take a function `f` on `ℝ^3` that is invariant under the rotations about the axis and even under
the reflection `(x, y, z) ↦ (x, y, -z)`. The rotation invariance turns the volume integral into
`2π` times an integral over the half plane `(r, θ)`, with the weight `r² sin θ`. The reflection
takes the polar angle `θ` to `π - θ`, so the two halves of the polar interval contribute the same
and the factor becomes `4π` on `θ ∈ [0, π/2]`. On the whole space the radius is then written as
`r = κ tan β`, which gives `r² dr = κ³ (sin β / cos² β)² dβ`. On the ball of radius `R` it is
written as `r = R s`, which gives `r² dr = R³ s² ds`. The pairing `F · H` of two rotation
equivariant fields is rotation invariant, and it is even under the reflection when both fields
obey the same reflection law, which is what "the same parity sector" means.

## Main results

* `integral_eq_quadrant_of_axisymmetric_even` (all integrable `f` that are rotation invariant and
  reflection even, all `κ > 0`):
  `∫ f = 4π κ³ ∫₀^{π/2} ∫₀^{π/2} (sin β / cos² β)² f (κ tan β, θ) sin θ dθ dβ`.
* `setIntegral_ball_eq_quadrant_of_axisymmetric_even` (all such `f` integrable on the ball, all
  `R ≥ 0`): `∫_{B(0, R)} f = 4π R³ ∫₀¹ ∫₀^{π/2} f (R s, θ) s² sin θ dθ ds`.
* `integral_inner_eq_quadrant`, `setIntegral_ball_inner_eq_quadrant` (all pairs of equivariant
  fields with reflection even pairing): the two formulas for `f = F · H`.
* `inner_equatorialReflection_of_sector` (all pairs of fields with one reflection sign): the
  pairing of two fields of one parity sector is reflection even.
* `integral_inner_eq_quadrant_frame` (family: fields with given weighted frame components on the
  open quadrant) and `integral_inner_eq_quadrant_of_tables` (family: fields known through
  continuous tables off the axis): the whole-space formula in frame components.

## Relations

Uses `integral_volume_of_axisymmetric`, `setIntegral_ball_of_axisymmetric`,
`integral_sphere_comp_polarAngle` and `integral_sphere_comp_polarAngle_of_symm`
(`AxisymmetricIntegration`), `integral_comp_scaled_tan` (`RadialCompactification`),
`isInvariantUnderAxisRotation_inner` and `intervalIntegral_congr_Ioo` (`FrameIntegration`),
`inner_eq_sum_frame` and `integral_eq_quadrant_of_compactified` (`CompactifiedQuadrant`),
`frame_pi_sub_eq` (`Symmetry`) and `meridian_pi_sub_of_reflection` (`Axisymmetric`).

`integral_eq_quadrant_of_compactified` is the same change of variables for a function that is known
only through a continuous profile off the axis; `integral_inner_eq_quadrant_of_tables` is its
case `f = F · H`. `lintegral_sq_norm_eq_quadrant` (`CompactifiedEnergy`) is the case `F = H` in
`ℝ≥0∞`, with no integrability hypothesis. `integral_ball_inner_eq_frame` (`FrameIntegration`) is
the ball formula before the fold at the equator and the scaling of the radius.

## What stays open

The fold `intervalIntegral_mul_sin_eq_two_mul_of_symm` is derived here from the two sphere
formulas. `AxisymmetricIntegration` has the fold of any symmetric integrand as a private lemma;
making that lemma public would replace this derivation. The ball formula is not stated for
tables of frame components; `inner_eq_sum_frame` and `intervalIntegral_congr_Ioo` give it in two
lines when it is needed.
-/

@[expose] public noncomputable section

namespace PDE.CoordinateSystems.Spherical

open MeasureTheory Set Metric Real
open scoped RealInnerProductSpace

/-! ### The fold at the equator -/

/-- **Folding a polar integral at the equator.** If `h (π - θ) = h θ` for every `θ`, then
`∫₀^π h θ sin θ dθ = 2 ∫₀^{π/2} h θ sin θ dθ`. No integrability is assumed: both sides are the
integral of `h (polarAngle ω)` over the unit sphere, divided by `2π`, by
`integral_sphere_comp_polarAngle` and `integral_sphere_comp_polarAngle_of_symm`. -/
theorem intervalIntegral_mul_sin_eq_two_mul_of_symm (h : ℝ → ℝ) (hsym : ∀ θ, h (π - θ) = h θ) :
    ∫ θ in (0 : ℝ)..π, h θ * sin θ = 2 * ∫ θ in (0 : ℝ)..(π / 2), h θ * sin θ := by
  have key := (integral_sphere_comp_polarAngle h).symm.trans
    (integral_sphere_comp_polarAngle_of_symm h hsym)
  refine mul_left_cancel₀ two_pi_pos.ne' ?_
  rw [key]
  ring

/-- **The fold on a meridian.** For a function `f` on `ℝ^3` that is even under the equatorial
reflection, a radius `r` and a constant `c`,
`∫₀^π f (r, θ, 0) c sin θ dθ = 2 ∫₀^{π/2} f (r, θ, 0) c sin θ dθ`: the reflection takes
`point r θ 0` to `point r (π - θ) 0`. -/
theorem intervalIntegral_point_mul_sin_eq_two_mul {f : ℝ^3 → ℝ}
    (hrefl : ∀ x, f (equatorialReflection x) = f x) (r c : ℝ) :
    ∫ θ in (0 : ℝ)..π, f (point r θ 0) * c * sin θ =
      2 * ∫ θ in (0 : ℝ)..(π / 2), f (point r θ 0) * c * sin θ :=
  intervalIntegral_mul_sin_eq_two_mul_of_symm (fun θ ↦ f (point r θ 0) * c) fun θ ↦ by
    show f (point r (π - θ) 0) * c = f (point r θ 0) * c
    rw [point_pi_sub, ← coe_equatorialReflection, hrefl]

/-! ### Scalar functions -/

/-- The radial Jacobian of `r = κ tan β` against an inner integral `I`:
`(κ / cos² β) (κ tan β)² = κ³ (sin β / cos² β)²`. -/
private theorem scaled_tan_jacobian {κ β : ℝ} (hc : cos β ≠ 0) (I : ℝ) :
    κ / cos β ^ 2 * (2 * ((κ * tan β) ^ 2 * I)) =
      2 * κ ^ 3 * ((sin β / cos β ^ 2) ^ 2 * I) := by
  rw [tan_eq_sin_div_cos]
  field_simp

/-- **The integral over `ℝ^3` on a quadrant of the compactified meridian.** Let `f` be integrable
on `ℝ^3`, invariant under the rotations about the axis and even under the equatorial reflection,
and let `κ > 0`. Then

`∫ f = 4π κ³ ∫₀^{π/2} ∫₀^{π/2} (sin β / cos² β)² f (point (κ tan β) θ 0) sin θ dθ dβ`.

The rotation invariance gives `2π` and the half plane `(r, θ)`, the reflection folds the polar
interval at the equator, and `r = κ tan β` turns `r² dr` into `κ³ (sin β / cos² β)² dβ`. Nothing
is assumed about the regularity of `f`. -/
theorem integral_eq_quadrant_of_axisymmetric_even {f : ℝ^3 → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hrot : IsInvariantUnderAxisRotation f) (hrefl : ∀ x, f (equatorialReflection x) = f x)
    (hf : Integrable f) :
    ∫ x, f x = 4 * π * κ ^ 3 * ∫ β in (0 : ℝ)..(π / 2), ∫ θ in (0 : ℝ)..(π / 2),
      (sin β / cos β ^ 2) ^ 2 * f (point (κ * tan β) θ 0) * sin θ := by
  -- the fold of the polar integral at every radius
  have hinner : ∀ r : ℝ, ∫ θ in (0 : ℝ)..π, f (point r θ 0) * r ^ 2 * sin θ =
      2 * ∫ θ in (0 : ℝ)..(π / 2), f (point r θ 0) * r ^ 2 * sin θ := fun r ↦
    intervalIntegral_point_mul_sin_eq_two_mul hrefl r (r ^ 2)
  -- the integrand after the substitution `r = κ tan β`
  have hjac : ∀ β ∈ Ioo (0 : ℝ) (π / 2),
      κ / cos β ^ 2 * (2 * ∫ θ in (0 : ℝ)..(π / 2),
        f (point (κ * tan β) θ 0) * (κ * tan β) ^ 2 * sin θ) =
      2 * κ ^ 3 * ∫ θ in (0 : ℝ)..(π / 2),
        (sin β / cos β ^ 2) ^ 2 * f (point (κ * tan β) θ 0) * sin θ := by
    intro β hβ
    have hc : cos β ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, pi_pos], hβ.2⟩).ne'
    have h1 : ∫ θ in (0 : ℝ)..(π / 2), f (point (κ * tan β) θ 0) * (κ * tan β) ^ 2 * sin θ =
        (κ * tan β) ^ 2 * ∫ θ in (0 : ℝ)..(π / 2), f (point (κ * tan β) θ 0) * sin θ := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun θ _ ↦ by ring
    have h2 : ∫ θ in (0 : ℝ)..(π / 2),
          (sin β / cos β ^ 2) ^ 2 * f (point (κ * tan β) θ 0) * sin θ =
        (sin β / cos β ^ 2) ^ 2 *
          ∫ θ in (0 : ℝ)..(π / 2), f (point (κ * tan β) θ 0) * sin θ := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun θ _ ↦ by ring
    rw [h1, h2]
    exact scaled_tan_jacobian hc _
  rw [integral_volume_of_axisymmetric hrot hf]
  simp only [hinner]
  rw [integral_comp_scaled_tan hκ, setIntegral_congr_fun measurableSet_Ioo hjac,
    integral_const_mul, intervalIntegral.integral_of_le (by positivity),
    integral_Ioc_eq_integral_Ioo]
  ring

/-- **The integral over a ball on a quadrant of the meridian.** Let `f` be integrable on the ball
`B(0, R)`, invariant under the rotations about the axis and even under the equatorial reflection.
Then, with the radius written as `R s`,

`∫_{B(0, R)} f = 4π R³ ∫₀¹ ∫₀^{π/2} f (point (R s) θ 0) s² sin θ dθ ds`.

The rotation invariance gives `2π`, the reflection folds the polar interval at the equator, and
`r = R s` turns `r² dr` into `R³ s² ds`. -/
theorem setIntegral_ball_eq_quadrant_of_axisymmetric_even {f : ℝ^3 → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hrot : IsInvariantUnderAxisRotation f) (hrefl : ∀ x, f (equatorialReflection x) = f x)
    (hf : IntegrableOn f (ball 0 R)) :
    ∫ x in ball (0 : ℝ^3) R, f x = 4 * π * R ^ 3 *
      ∫ s in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(π / 2), f (point (R * s) θ 0) * s ^ 2 * sin θ := by
  -- the fold of the polar integral at every radius
  have hinner : ∀ r : ℝ, ∫ θ in (0 : ℝ)..π, f (point r θ 0) * r ^ 2 * sin θ =
      2 * ∫ θ in (0 : ℝ)..(π / 2), f (point r θ 0) * r ^ 2 * sin θ := fun r ↦
    intervalIntegral_point_mul_sin_eq_two_mul hrefl r (r ^ 2)
  -- the factor `R²` of `(R s)²` leaves the polar integral
  have hscale : ∀ s : ℝ,
      2 * ∫ θ in (0 : ℝ)..(π / 2), f (point (R * s) θ 0) * (R * s) ^ 2 * sin θ =
        2 * R ^ 2 * ∫ θ in (0 : ℝ)..(π / 2), f (point (R * s) θ 0) * s ^ 2 * sin θ := fun s ↦ by
    rw [mul_assoc, ← intervalIntegral.integral_const_mul (R ^ 2)]
    congr 1
    exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  -- the substitution `r = R s`
  have hsub : ∀ g : ℝ → ℝ, ∫ r in (0 : ℝ)..R, g r = R * ∫ s in (0 : ℝ)..1, g (R * s) :=
    fun g ↦ by rw [intervalIntegral.mul_integral_comp_mul_left, mul_zero, mul_one]
  rw [setIntegral_ball_of_axisymmetric hrot hf]
  simp only [hinner]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR,
    hsub (fun r ↦ 2 * ∫ θ in (0 : ℝ)..(π / 2), f (point r θ 0) * r ^ 2 * sin θ)]
  simp only [hscale]
  rw [intervalIntegral.integral_const_mul]
  ring

/-! ### Pairings of two fields of one parity sector -/

/-- **Two fields of one parity sector have a reflection even pairing.** If `F` and `H` obey the
same reflection law `u (σ x) = ε σ (u x)` under the equatorial reflection `σ`, with `ε = 1` (even
sector) or `ε = -1` (odd sector), then `F (σ x) · H (σ x) = F x · H x`: `σ` is an isometry and
`ε² = 1`. -/
theorem inner_equatorialReflection_of_sector {F H : ℝ^3 → ℝ^3} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hF : ∀ x, F (equatorialReflection x) = ε • equatorialReflection (F x))
    (hH : ∀ x, H (equatorialReflection x) = ε • equatorialReflection (H x)) (x : ℝ^3) :
    ⟪F (equatorialReflection x), H (equatorialReflection x)⟫ = ⟪F x, H x⟫ := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [hF, hH, real_inner_smul_left, real_inner_smul_right, LinearIsometryEquiv.inner_map_map,
    ← mul_assoc, hε2, one_mul]

/-- **Frame components at the reflected polar angle.** If `u (σ x) = ε σ (u x)` for the equatorial
reflection `σ`, then the radial, polar and azimuthal components of `u` at the polar angle `π - θ`
are `ε`, `-ε` and `ε` times those at `θ`: the reflection carries the frame at `θ` to the frame at
`π - θ` with the polar vector reversed (`frame_pi_sub_eq`). -/
theorem inner_frame_pi_sub_of_reflection {u : ℝ^3 → ℝ^3} {ε : ℝ}
    (hu : ∀ x, u (equatorialReflection x) = ε • equatorialReflection (u x)) (r θ φ : ℝ)
    (k : Fin 3) :
    ⟪frame (π - θ) φ k, u (point r (π - θ) φ)⟫ =
      ε * (![1, -1, 1] : Fin 3 → ℝ) k * ⟪frame θ φ k, u (point r θ φ)⟫ := by
  rw [frame_pi_sub_eq, meridian_pi_sub_of_reflection hu, real_inner_smul_left,
    real_inner_smul_right, ← coe_equatorialReflection, LinearIsometryEquiv.inner_map_map]
  ring

/-- **The pairing of two axisymmetric fields over `ℝ^3` on a quadrant.** Let `F` and `H` be
equivariant under the rotations about the axis, let their pairing be even under the equatorial
reflection and integrable, and let `κ > 0`. With `w = sin β / cos² β`,

`∫ F · H = 4π κ³ ∫₀^{π/2} ∫₀^{π/2} (w F) · (w H) sin θ dθ dβ`,

the fields taken at the point of radius `κ tan β` and polar angle `θ` of the meridian of azimuth
zero. This is `integral_eq_quadrant_of_axisymmetric_even` for `f = F · H`. -/
theorem integral_inner_eq_quadrant {F H : ℝ^3 → ℝ^3} {κ : ℝ} (hκ : 0 < κ)
    (hF : IsEquivariantUnderAxisRotation F) (hH : IsEquivariantUnderAxisRotation H)
    (hrefl : ∀ x, ⟪F (equatorialReflection x), H (equatorialReflection x)⟫ = ⟪F x, H x⟫)
    (hint : Integrable fun x ↦ ⟪F x, H x⟫) :
    ∫ x, ⟪F x, H x⟫ = 4 * π * κ ^ 3 * ∫ β in (0 : ℝ)..(π / 2), ∫ θ in (0 : ℝ)..(π / 2),
      ⟪(sin β / cos β ^ 2) • F (point (κ * tan β) θ 0),
        (sin β / cos β ^ 2) • H (point (κ * tan β) θ 0)⟫ * sin θ := by
  rw [integral_eq_quadrant_of_axisymmetric_even hκ (isInvariantUnderAxisRotation_inner hF hH)
    hrefl hint]
  congr 1
  refine intervalIntegral.integral_congr fun β _ ↦ intervalIntegral.integral_congr fun θ _ ↦ ?_
  show (sin β / cos β ^ 2) ^ 2 * ⟪F (point (κ * tan β) θ 0), H (point (κ * tan β) θ 0)⟫ * sin θ =
    ⟪(sin β / cos β ^ 2) • F (point (κ * tan β) θ 0),
      (sin β / cos β ^ 2) • H (point (κ * tan β) θ 0)⟫ * sin θ
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

/-- **The pairing of two axisymmetric fields over a ball on a quadrant.** Let `F` and `H` be
equivariant under the rotations about the axis, and let their pairing be even under the equatorial
reflection and integrable on `B(0, R)`. Then

`∫_{B(0, R)} F · H = 4π R³ ∫₀¹ ∫₀^{π/2} F · H s² sin θ dθ ds`,

the fields taken at the point of radius `R s` and polar angle `θ` of the meridian of azimuth
zero. This is `setIntegral_ball_eq_quadrant_of_axisymmetric_even` for `f = F · H`. -/
theorem setIntegral_ball_inner_eq_quadrant {F H : ℝ^3 → ℝ^3} {R : ℝ} (hR : 0 ≤ R)
    (hF : IsEquivariantUnderAxisRotation F) (hH : IsEquivariantUnderAxisRotation H)
    (hrefl : ∀ x, ⟪F (equatorialReflection x), H (equatorialReflection x)⟫ = ⟪F x, H x⟫)
    (hint : IntegrableOn (fun x ↦ ⟪F x, H x⟫) (ball 0 R)) :
    ∫ x in ball (0 : ℝ^3) R, ⟪F x, H x⟫ = 4 * π * R ^ 3 *
      ∫ s in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(π / 2),
        ⟪F (point (R * s) θ 0), H (point (R * s) θ 0)⟫ * s ^ 2 * sin θ :=
  setIntegral_ball_eq_quadrant_of_axisymmetric_even hR
    (isInvariantUnderAxisRotation_inner hF hH) hrefl hint

/-! ### Frame components and tables -/

/-- **The whole-space pairing in weighted frame components.** In the setting of
`integral_inner_eq_quadrant`, suppose that on the open quadrant `(0, π/2)²` the frame components
of `(sin β / cos² β) F` and `(sin β / cos² β) H` at the meridian point of radius `κ tan β` are
`S k β θ` and `T k β θ`. Then

`∫ F · H = 4π κ³ ∫₀^{π/2} ∫₀^{π/2} (∑ₖ S k β θ T k β θ) sin θ dθ dβ`.

The frame is orthonormal, so the pairing is the sum of the products of the components
(`inner_eq_sum_frame`), and the values on the boundary of the quadrant do not matter. -/
theorem integral_inner_eq_quadrant_frame {F H : ℝ^3 → ℝ^3} {κ : ℝ} (hκ : 0 < κ)
    (hF : IsEquivariantUnderAxisRotation F) (hH : IsEquivariantUnderAxisRotation H)
    (hrefl : ∀ x, ⟪F (equatorialReflection x), H (equatorialReflection x)⟫ = ⟪F x, H x⟫)
    (hint : Integrable fun x ↦ ⟪F x, H x⟫) {S T : Fin 3 → ℝ → ℝ → ℝ}
    (hS : ∀ β ∈ Ioo (0 : ℝ) (π / 2), ∀ θ ∈ Ioo (0 : ℝ) (π / 2), ∀ k,
      sin β / cos β ^ 2 * ⟪frame θ 0 k, F (point (κ * tan β) θ 0)⟫ = S k β θ)
    (hT : ∀ β ∈ Ioo (0 : ℝ) (π / 2), ∀ θ ∈ Ioo (0 : ℝ) (π / 2), ∀ k,
      sin β / cos β ^ 2 * ⟪frame θ 0 k, H (point (κ * tan β) θ 0)⟫ = T k β θ) :
    ∫ x, ⟪F x, H x⟫ = 4 * π * κ ^ 3 * ∫ β in (0 : ℝ)..(π / 2), ∫ θ in (0 : ℝ)..(π / 2),
      (∑ k, S k β θ * T k β θ) * sin θ := by
  rw [integral_inner_eq_quadrant hκ hF hH hrefl hint]
  congr 1
  refine intervalIntegral_congr_Ioo (by positivity) fun β hβ ↦
    intervalIntegral_congr_Ioo (by positivity) fun θ hθ ↦ ?_
  show ⟪(sin β / cos β ^ 2) • F (point (κ * tan β) θ 0),
      (sin β / cos β ^ 2) • H (point (κ * tan β) θ 0)⟫ * sin θ =
    (∑ k, S k β θ * T k β θ) * sin θ
  rw [inner_eq_sum_frame θ 0]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_smul_right, real_inner_smul_right, hS β hβ θ hθ k, hT β hβ θ hθ k]

/-- **The whole-space pairing from continuous tables.** Let `F · H` be integrable on `ℝ^3` and
`κ > 0`. Suppose that off the axis, at radius `κ tan β` with `β ∈ (0, π/2)` and polar angle
`θ ∈ (0, π)`, the frame components of `(sin β / cos² β) F` and `(sin β / cos² β) H` are the values
`S k β θ` and `T k β θ` of continuous functions that do not depend on the azimuth, and that
`∑ₖ S k β θ T k β θ` is even under `θ ↦ π - θ`. Then

`∫ F · H = 4π κ³ ∫₀^{π/2} ∫₀^{π/2} (∑ₖ S k β θ T k β θ) sin θ dθ dβ`.

This is `integral_eq_quadrant_of_compactified` for `f = F · H`, and the polarized form of
`lintegral_sq_norm_eq_quadrant`. No symmetry of `F` and `H` on the axis is assumed. -/
theorem integral_inner_eq_quadrant_of_tables {F H : ℝ^3 → ℝ^3} {κ : ℝ} (hκ : 0 < κ)
    (hint : Integrable fun x ↦ ⟪F x, H x⟫) {S T : Fin 3 → ℝ → ℝ → ℝ}
    (hSc : ∀ k, Continuous (Function.uncurry (S k)))
    (hTc : ∀ k, Continuous (Function.uncurry (T k)))
    (hS : ∀ β ∈ Ioo (0 : ℝ) (π / 2), ∀ θ ∈ Ioo (0 : ℝ) π, ∀ φ k,
      sin β / cos β ^ 2 * ⟪frame θ φ k, F (point (κ * tan β) θ φ)⟫ = S k β θ)
    (hT : ∀ β ∈ Ioo (0 : ℝ) (π / 2), ∀ θ ∈ Ioo (0 : ℝ) π, ∀ φ k,
      sin β / cos β ^ 2 * ⟪frame θ φ k, H (point (κ * tan β) θ φ)⟫ = T k β θ)
    (hsym : ∀ β θ, ∑ k, S k β (π - θ) * T k β (π - θ) = ∑ k, S k β θ * T k β θ) :
    ∫ x, ⟪F x, H x⟫ = 4 * π * κ ^ 3 * ∫ β in (0 : ℝ)..(π / 2), ∫ θ in (0 : ℝ)..(π / 2),
      (∑ k, S k β θ * T k β θ) * sin θ := by
  have hc : Continuous fun p : ℝ × ℝ ↦ ∑ k, S k p.1 p.2 * T k p.1 p.2 :=
    continuous_finsetSum _ fun k _ ↦ (hSc k).mul (hTc k)
  refine integral_eq_quadrant_of_compactified (f := fun x ↦ ⟪F x, H x⟫)
    (G := fun β θ ↦ ∑ k, S k β θ * T k β θ) hint hκ hc (fun β hβ θ hθ φ ↦ ?_) hsym
  show sin β ^ 2 / cos β ^ 4 * ⟪F (point (κ * tan β) θ φ), H (point (κ * tan β) θ φ)⟫ =
    ∑ k, S k β θ * T k β θ
  rw [inner_eq_sum_frame θ φ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← hS β hβ θ hθ φ k, ← hT β hβ θ hθ φ k]
  ring

/-- **Tables of one parity sector have an even product.** If the frame components `S` and `T`
both have the reflection signs of one sector at `(β, θ)`, that is `ε`, `-ε`, `ε` for the radial,
polar and azimuthal components under `θ ↦ π - θ`, with `ε = 1` or `ε = -1`, then
`∑ₖ S k β (π - θ) T k β (π - θ) = ∑ₖ S k β θ T k β θ`. This is the hypothesis `hsym` of
`integral_inner_eq_quadrant_of_tables`. -/
theorem sum_mul_pi_sub_of_sector {S T : Fin 3 → ℝ → ℝ → ℝ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {β θ : ℝ} (hS : ∀ k, S k β (π - θ) = ε * (![1, -1, 1] : Fin 3 → ℝ) k * S k β θ)
    (hT : ∀ k, T k β (π - θ) = ε * (![1, -1, 1] : Fin 3 → ℝ) k * T k β θ) :
    ∑ k, S k β (π - θ) * T k β (π - θ) = ∑ k, S k β θ * T k β θ := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : (![1, -1, 1] : Fin 3 → ℝ) k * (![1, -1, 1] : Fin 3 → ℝ) k = 1 := by
    fin_cases k <;> simp
  rw [hS k, hT k]
  linear_combination (S k β θ * T k β θ) * (ε * ε * hk + hε2)

end PDE.CoordinateSystems.Spherical
