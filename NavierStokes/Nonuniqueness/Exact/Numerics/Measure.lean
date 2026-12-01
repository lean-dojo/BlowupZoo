/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.CoordinateSystems.Spherical.QuadrantIntegration

/-!
# The measure of Section 7: physical inner products in the coordinates of the data

## Motivation

Section 7 of arXiv:2509.25116v3 (p. 65) computes every `L²` inner product of Section 4.5 in the
coordinates `(β, θ)` of the stored fields. Which integral over the quadrant `[0, π/2]²` is the
physical inner product over `ℝ³`, and which one is the inner product over the ball?

## The idea

The fields are axisymmetric, so the azimuth integrates to `2π`. Two fields of the same parity
sector have a pairing that is even under `z ↦ -z`, so the polar angle folds at the equator and
gives another factor `2`. The physical radius is `ρ = κ tan β`, and `ρ² dρ` becomes
`κ³ w(β)² dβ` with `w(β) = sin β / cos² β`. On the ball the radius is `ρ = R₀ s`, and `ρ² dρ`
becomes `R₀³ s² ds`. The data of the paper have `κ = 22` and `R₀ = 32`.

## Main results

* `weight`: the weight `w(β) = sin β / cos² β` of p. 65.
* `physical_inner_product` (all `κ > 0`, all pairs of axisymmetric fields of one parity sector
  with integrable pairing): `∫_{ℝ³} F · H = 4π κ³ ∫₀^{π/2} ∫₀^{π/2} (wF) · (wH) sin θ dθ dβ`.
* `physical_inner_product_data` (the same pairs, `κ = 22`): the formula as p. 65 uses it.
* `ball_inner_product` (all `R₀ ≥ 0`, all such pairs with pairing integrable on the ball):
  `∫_{B(0, R₀)} F · H = 4π R₀³ ∫₀¹ ∫₀^{π/2} F · H s² sin θ dθ ds`.
* `ball_inner_product_data` (the same pairs, `R₀ = 32`).

## Relations

Both formulas are `PDE.CoordinateSystems.Spherical.integral_inner_eq_quadrant` and
`setIntegral_ball_inner_eq_quadrant` with the parity hypothesis discharged by
`inner_equatorialReflection_of_sector`. For fields given by tables of weighted frame components
use `integral_inner_eq_quadrant_frame` (fields with a reflection law) or
`integral_inner_eq_quadrant_of_tables` (continuous tables with an even product, nothing assumed
on the axis). The squared norm of one field, with values in `ℝ≥0∞` and no integrability
hypothesis, is `PDE.CoordinateSystems.Spherical.lintegral_sq_norm_eq_quadrant`; level 8 uses it
for the residual in `CandidateCoefficients.compactifiedResidualEnergy_eq_quadrant`.
`weight_eq_tan_div_cos` links `weight` to the form `tan β / cos β` that the chain rule of
Section 7.4 uses.

## What stays open

The sentence "All derivatives and norms in Section 4.5 are physical ones" (p. 65) is a
convention, not a claim; each certificate of Section 4.5.1 applies one of the two formulas to
its own fields. The parity sector is stated here by the reflection law at every point; the
sector of level 8, `NavierStokes.Nonuniqueness.IsEvenAxisymmetric`, holds almost everywhere, and
the passage from it to a representative with the pointwise law is not proved here.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.Numerics

open MeasureTheory Set Metric Real PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open scoped RealInnerProductSpace

/-- The weight `w(β) = sin β / cos² β` of Section 7 (arXiv:2509.25116v3, p. 65). With the
radius `ρ = κ tan β` the volume element is `ρ² dρ = κ³ w(β)² dβ`, so a field multiplied by `w`
has its physical `L²` norm as a plain integral in `β`. -/
def weight (β : ℝ) : ℝ := sin β / cos β ^ 2

/-- The weight in the form `tan β / cos β`, the function whose derivatives the code bounds in
`tan_over_cos_deriv_Linf_bounds`. The identity holds at every `β`, also where `cos β = 0` and
both sides are `0` by the convention for division. -/
theorem weight_eq_tan_div_cos (β : ℝ) : weight β = tan β / cos β := by
  rw [weight, tan_eq_sin_div_cos, div_div, sq]

/-- **Section 7, p. 65: the physical inner product over `ℝ³`.** "For axisymmetric fields in the
same prescribed parity sector, set `w(β) = sin β / cos² β`. Physical inner products are
`4πκ³ ∫₀^{π/2} ∫₀^{π/2} (wF) · (wH) sin θ dθ dβ`."

Let `F` and `H` be equivariant under the rotations about the axis and obey the same reflection
law `u (σ x) = ε σ (u x)` under `σ (x, y, z) = (x, y, -z)`, with `ε = 1` (even sector) or
`ε = -1` (odd sector), and let `F · H` be integrable. Then for every `κ > 0` the integral of
`F · H` over `ℝ³` is the printed integral, with `F` and `H` taken at the point of radius
`κ tan β` and polar angle `θ` of the meridian of azimuth zero. The equatorial factor `2` uses
that `F · H` is even under `θ ↦ π - θ`, which is where the common sector enters. The proof is
`integral_inner_eq_quadrant`. -/
theorem physical_inner_product {F H : ℝ^3 → ℝ^3} {κ : ℝ} (hκ : 0 < κ)
    (hF : IsEquivariantUnderAxisRotation F) (hH : IsEquivariantUnderAxisRotation H)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hFε : ∀ x, F (equatorialReflection x) = ε • equatorialReflection (F x))
    (hHε : ∀ x, H (equatorialReflection x) = ε • equatorialReflection (H x))
    (hint : Integrable fun x ↦ ⟪F x, H x⟫) :
    ∫ x, ⟪F x, H x⟫ = 4 * π * κ ^ 3 * ∫ β in (0 : ℝ)..(π / 2), ∫ θ in (0 : ℝ)..(π / 2),
      ⟪weight β • F (point (κ * tan β) θ 0), weight β • H (point (κ * tan β) θ 0)⟫ * sin θ :=
  integral_inner_eq_quadrant hκ hF hH (inner_equatorialReflection_of_sector hε hFε hHε) hint

/-- **Section 7, p. 65, with the scale of the data.** "In the supplied verification data, the
physical radius is `ρ = κr = κ tan β`, with `κ = 22`." The physical inner product of two
axisymmetric fields of one parity sector is
`4π · 22³ ∫₀^{π/2} ∫₀^{π/2} (wF) · (wH) sin θ dθ dβ`, the fields taken at radius `22 tan β`. This
is `physical_inner_product` at `κ = 22`. -/
theorem physical_inner_product_data {F H : ℝ^3 → ℝ^3}
    (hF : IsEquivariantUnderAxisRotation F) (hH : IsEquivariantUnderAxisRotation H)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hFε : ∀ x, F (equatorialReflection x) = ε • equatorialReflection (F x))
    (hHε : ∀ x, H (equatorialReflection x) = ε • equatorialReflection (H x))
    (hint : Integrable fun x ↦ ⟪F x, H x⟫) :
    ∫ x, ⟪F x, H x⟫ = 4 * π * 22 ^ 3 * ∫ β in (0 : ℝ)..(π / 2), ∫ θ in (0 : ℝ)..(π / 2),
      ⟪weight β • F (point (22 * tan β) θ 0), weight β • H (point (22 * tan β) θ 0)⟫ * sin θ :=
  physical_inner_product (by norm_num) hF hH hε hFε hHε hint

/-- **Section 7, p. 65: the inner product over the ball.** "On the finite ball we use
`s = ρ/R₀` ... Equivalently, on the ball they are `4πR₀³ ∫₀¹ ∫₀^{π/2} F · H s² sin θ dθ ds`."

Let `F` and `H` be equivariant under the rotations about the axis and obey the same reflection
law with sign `ε = 1` or `ε = -1`, and let `F · H` be integrable on the ball `B(0, R₀)`. Then the
integral of `F · H` over the ball is the printed integral, with `F` and `H` taken at the point of
radius `R₀ s` and polar angle `θ` of the meridian of azimuth zero. The proof is
`setIntegral_ball_inner_eq_quadrant`. -/
theorem ball_inner_product {F H : ℝ^3 → ℝ^3} {R₀ : ℝ} (hR : 0 ≤ R₀)
    (hF : IsEquivariantUnderAxisRotation F) (hH : IsEquivariantUnderAxisRotation H)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hFε : ∀ x, F (equatorialReflection x) = ε • equatorialReflection (F x))
    (hHε : ∀ x, H (equatorialReflection x) = ε • equatorialReflection (H x))
    (hint : IntegrableOn (fun x ↦ ⟪F x, H x⟫) (ball 0 R₀)) :
    ∫ x in ball (0 : ℝ^3) R₀, ⟪F x, H x⟫ = 4 * π * R₀ ^ 3 *
      ∫ s in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(π / 2),
        ⟪F (point (R₀ * s) θ 0), H (point (R₀ * s) θ 0)⟫ * s ^ 2 * sin θ :=
  setIntegral_ball_inner_eq_quadrant hR hF hH (inner_equatorialReflection_of_sector hε hFε hHε)
    hint

/-- **Section 7, p. 65, with the radius of the data.** "On the finite ball we use `s = ρ/R₀`,
`R₀ = 32`." The inner product over `B(0, 32)` of two axisymmetric fields of one parity sector is
`4π · 32³ ∫₀¹ ∫₀^{π/2} F · H s² sin θ dθ ds`, the fields taken at radius `32 s`. This is
`ball_inner_product` at `R₀ = 32`. -/
theorem ball_inner_product_data {F H : ℝ^3 → ℝ^3}
    (hF : IsEquivariantUnderAxisRotation F) (hH : IsEquivariantUnderAxisRotation H)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hFε : ∀ x, F (equatorialReflection x) = ε • equatorialReflection (F x))
    (hHε : ∀ x, H (equatorialReflection x) = ε • equatorialReflection (H x))
    (hint : IntegrableOn (fun x ↦ ⟪F x, H x⟫) (ball 0 32)) :
    ∫ x in ball (0 : ℝ^3) 32, ⟪F x, H x⟫ = 4 * π * 32 ^ 3 *
      ∫ s in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(π / 2),
        ⟪F (point (32 * s) θ 0), H (point (32 * s) θ 0)⟫ * s ^ 2 * sin θ :=
  ball_inner_product (by norm_num) hF hH hε hFε hHε hint

end NavierStokes.Nonuniqueness.Exact.Numerics
