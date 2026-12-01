/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.Calculus.Deriv.Reflection
public import Upstream.PDEAtlas.Analysis.Calculus.ReflectionDeriv
public import Upstream.PDEAtlas.CoordinateSystems.Spherical.QuadrantIntegration
public import PDE.CoordinateSystems.Spherical.Axisymmetric
public import PDE.CoordinateSystems.Spherical.Calculus
public import PDE.CoordinateSystems.Spherical.Inverse
public import PDE.CoordinateSystems.Spherical.Symmetry
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# Spherical components of axisymmetric fields on the axis, on the equator and at the origin

## Motivation

A field is axisymmetric, and even or odd under the reflection `z ↦ -z`. Which conditions do its
radial, polar and azimuthal components satisfy at the polar angles `θ = 0` and `θ = π/2` and at
the radius `r = 0`, and is the reflection law the same as a law for the components?

## The idea

The spherical point `point r θ φ` and the frame `frame θ φ` are defined for all real `r` and
`θ`. Two identities continue a meridian across the axis and across the origin:

* `point r (-θ) φ` is `point r θ φ` turned by the angle `π` about the axis. The radial vector
  turns with it, and the polar and azimuthal vectors turn and change sign.
* `point (-r) θ φ = -point r θ φ`, and `x ↦ -x` is the half turn followed by the reflection.

So for a field `u` that is equivariant under the rotations, `u_r(r, ·)` is even in `θ` and
`u_θ(r, ·)`, `u_φ(r, ·)` are odd. An odd function vanishes at `0`, and the derivative of an even
function vanishes at `0`. This gives a Dirichlet condition for `u_θ`, `u_φ` and a Neumann
condition for `u_r` and for every invariant scalar at `θ = 0`. No smoothness enters, because
Mathlib's derivative is total.

At the equator the same argument is run with the reflection `θ ↦ π - θ`, which is the
reflection `σ` in the plane `z = 0`: a field with `u (σ x) = ε σ (u x)` has components with the
signs `ε`, `-ε`, `ε`, and the centre of `θ ↦ π - θ` is `π/2`. The component law holds for all
`(r, θ, φ)` exactly when the law for the field holds at every point, since every point is a
spherical point and the frame is a basis.

At the origin an equivariant field is fixed by the half turn, so `u 0` is a multiple of `e_z`.
Its components in the frame at `(θ, φ)` are those of `e_z`: `(cos θ, -sin θ, 0)`. If moreover
`u (σ x) = σ (u x)`, the third coordinate of `u 0` vanishes too, and `u 0 = 0`.

## Main results

Scope of each: all fields `u : ℝ^3 → ℝ^3` and all functions on `ℝ^3` with the stated symmetry,
all real `r`, `θ`, `φ`. No continuity is assumed except in
`continuousAt_inner_frame_point_radius`.

* `frame_neg_eq`, `point_neg_polar`, `point_neg_radius`,
  `equatorialReflection_axisRotation_pi`: the two continuations.
* `inner_frame_neg_of_isEquivariantUnderAxisRotation`: the components at `-θ` are the components
  at `θ` with the signs `(1, -1, -1)`.
* `inner_frame_zero_eq_zero_of_isEquivariantUnderAxisRotation`,
  `deriv_inner_frame_zero_eq_zero_of_isEquivariantUnderAxisRotation`,
  `deriv_comp_point_zero_of_isInvariantUnderAxisRotation`: the conditions at `θ = 0`.
* `reflection_iff_inner_frame_pi_sub`: `u (σ x) = ε σ (u x)` for all `x` is the component law
  under `θ ↦ π - θ` for all `(r, θ, φ)`.
* `inner_frame_pi_div_two_eq_zero_of_reflection`,
  `deriv_inner_frame_pi_div_two_eq_zero_of_reflection`,
  `comp_point_pi_div_two_eq_zero_of_reflection`,
  `deriv_comp_point_pi_div_two_eq_zero_of_reflection`: the conditions at `θ = π/2`.
* `apply_zero_eq_smul_single_of_isEquivariantUnderAxisRotation`,
  `apply_zero_eq_zero_of_isEquivariantUnderAxisRotation_of_reflection`,
  `inner_frame_point_zero_of_apply_zero`, `continuousAt_inner_frame_point_radius`,
  `deriv_comp_point_radius_zero_of_reflection`: the origin.
* `apply_point_eq_frameVector_of_isEquivariantUnderAxisRotation`: an equivariant field is the
  frame vector of its components on the meridian of azimuth zero, at every spherical point.

## Relations

Uses `axisRotation_frame`, `inner_frame_of_isEquivariantUnderAxisRotation`, `point_pi_sub`
(`PDE.CoordinateSystems.Spherical.Axisymmetric`), `frame_pi_sub_eq` (`Symmetry`),
`inner_frame_pi_sub_of_reflection` (`QuadrantIntegration`, the direction from the field to the
components), `ext_frame` (`Calculus`), `point_norm_polarAngle_azimuthalAngle` (`Inverse`) and
`PDE.Analysis.apply_half_eq_zero_of_reflection_neg` (`Analysis/Calculus/ReflectionDeriv`) and
`PDE.Analysis.deriv_eq_zero_of_forall_sub_eq` (`Analysis/Calculus/Deriv/Reflection`).
`NavierStokes.Nonuniqueness.Exact.Construction.Symmetry` states Section 5.2 of
arXiv:2509.25116v3 with them.

## What stays open

The conditions are consequences of the symmetries. The converse, that a profile on the quadrant
with these conditions extends to a field of a given smoothness on `ℝ^3`, is not treated. For
that the higher derivatives need conditions too, which the paper does not print.
-/

@[expose] public noncomputable section

open scoped RealInnerProductSpace

namespace PDE.CoordinateSystems

open Real

/-! ### The half turn and the origin -/

/-- The half turn about the axis followed by the equatorial reflection is `x ↦ -x`. -/
theorem equatorialReflection_axisRotation_pi (x : ℝ^3) :
    equatorialReflection (axisRotation π x) = -x := by
  ext i
  fin_cases i <;> simp

/-- **An axisymmetric field at the origin points along the axis.** If `u` is equivariant under
the rotations about the axis, then `u 0 = (u 0)₃ e_z`. The half turn fixes the origin, so it
fixes `u 0`, and it reverses the first two coordinates. No continuity is assumed. -/
theorem apply_zero_eq_smul_single_of_isEquivariantUnderAxisRotation {u : ℝ^3 → ℝ^3}
    (hu : IsEquivariantUnderAxisRotation u) :
    u 0 = u 0 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  have h := hu π 0
  rw [show axisRotation π (0 : ℝ^3) = 0 from map_zero (axialRotation π)] at h
  have h0 := congrArg (fun w : ℝ^3 ↦ w 0) h
  have h1 := congrArg (fun w : ℝ^3 ↦ w 1) h
  simp only [axisRotation_apply_zero, axisRotation_apply_one, Real.cos_pi, Real.sin_pi]
    at h0 h1
  have h0' : u 0 0 = 0 := by linarith
  have h1' : u 0 1 = 0 := by linarith
  ext i
  fin_cases i <;> simp [h0', h1']

/-- **An axisymmetric field that is even in `z` vanishes at the origin.** If `u` is equivariant
under the rotations about the axis and `u (σ x) = σ (u x)` for the equatorial reflection `σ`,
then `u 0 = 0`: the reflection fixes the origin and reverses the third coordinate of `u 0`, and
the first two vanish by `apply_zero_eq_smul_single_of_isEquivariantUnderAxisRotation`. -/
theorem apply_zero_eq_zero_of_isEquivariantUnderAxisRotation_of_reflection {u : ℝ^3 → ℝ^3}
    (hu : IsEquivariantUnderAxisRotation u)
    (hσ : ∀ x, u (equatorialReflection x) = equatorialReflection (u x)) : u 0 = 0 := by
  have h := hσ 0
  rw [map_zero] at h
  have h2 := congrArg (fun w : ℝ^3 ↦ w 2) h
  simp only [equatorialReflection_apply_two] at h2
  have h2' : u 0 2 = 0 := by linarith
  rw [apply_zero_eq_smul_single_of_isEquivariantUnderAxisRotation hu, h2', zero_smul]

namespace Spherical

/-! ### The frame and the point at the polar angle `-θ` and at the radius `-r` -/

/-- The radial vector at the polar angle `-θ` is the radial vector at `θ`, turned by `π` about
the axis. -/
theorem radialFrame_neg (θ φ : ℝ) : radialFrame (-θ) φ = axisRotation π (radialFrame θ φ) := by
  ext i
  fin_cases i <;> simp [radialFrame, axisRotation]

/-- The polar vector at the polar angle `-θ` is minus the polar vector at `θ`, turned by `π`
about the axis. -/
theorem polarFrame_neg (θ φ : ℝ) : polarFrame (-θ) φ = -axisRotation π (polarFrame θ φ) := by
  ext i
  fin_cases i <;> simp [polarFrame, axisRotation]

/-- The half turn about the axis reverses the azimuthal vector. -/
theorem axisRotation_pi_azimuthalFrame (φ : ℝ) :
    axisRotation π (azimuthalFrame φ) = -azimuthalFrame φ := by
  ext i
  fin_cases i <;> simp [azimuthalFrame, axisRotation]

/-- The frame at the polar angle `-θ` is the frame at `θ` turned by `π` about the axis, with the
signs `(1, -1, -1)` for the radial, polar and azimuthal vectors. -/
theorem frame_neg_eq (θ φ : ℝ) (k : Fin 3) :
    frame (-θ) φ k = (![1, -1, -1] : Fin 3 → ℝ) k • axisRotation π (frame θ φ k) := by
  fin_cases k
  · simp [frame, radialFrame_neg]
  · simp [frame, polarFrame_neg]
  · simp [frame, axisRotation_pi_azimuthalFrame]

/-- The spherical point at the polar angle `-θ` is the point at `θ` turned by `π` about the
axis. -/
theorem point_neg_polar (r θ φ : ℝ) : point r (-θ) φ = axisRotation π (point r θ φ) := by
  rw [point, point, radialFrame_neg, axisRotation_smul]

/-- The spherical point at the radius `-r` is the reflection of the point at `r` in the
origin. -/
theorem point_neg_radius (r θ φ : ℝ) : point (-r) θ φ = -point r θ φ := by
  rw [point, point, neg_smul]

/-- Every point of `ℝ^3` is a spherical point. The origin has the radius `0`. -/
theorem exists_point_eq (x : ℝ^3) : ∃ r θ φ : ℝ, point r θ φ = x := by
  by_cases hx : x = 0
  · exact ⟨0, 0, 0, by rw [hx, point, zero_smul]⟩
  · exact ⟨‖x‖, polarAngle x, azimuthalAngle x, point_norm_polarAngle_azimuthalAngle hx⟩

/-! ### Components of an axisymmetric field under `θ ↦ -θ`: the conditions at `θ = 0` -/

/-- **Components at the polar angle `-θ`.** For a field `u` that is equivariant under the
rotations about the axis, the radial component is even in the polar angle and the polar and
azimuthal components are odd:
`u_k(r, -θ, φ) = s_k u_k(r, θ, φ)` with `s = (1, -1, -1)`. The point at `-θ` is the point at `θ`
turned by `π`, and the frame turns with it up to these signs (`frame_neg_eq`). -/
theorem inner_frame_neg_of_isEquivariantUnderAxisRotation {u : ℝ^3 → ℝ^3}
    (hu : IsEquivariantUnderAxisRotation u) (r θ φ : ℝ) (k : Fin 3) :
    ⟪frame (-θ) φ k, u (point r (-θ) φ)⟫ =
      (![1, -1, -1] : Fin 3 → ℝ) k * ⟪frame θ φ k, u (point r θ φ)⟫ := by
  rw [frame_neg_eq, point_neg_polar, hu, real_inner_smul_left, inner_axisRotation_axisRotation]

/-- A function that is invariant under the rotations about the axis is even in the polar
angle: `P(r, -θ, φ) = P(r, θ, φ)`. -/
theorem comp_point_neg_polar_of_isInvariantUnderAxisRotation {G : Type*} {P : ℝ^3 → G}
    (hP : IsInvariantUnderAxisRotation P) (r θ φ : ℝ) :
    P (point r (-θ) φ) = P (point r θ φ) := by
  rw [point_neg_polar, hP]

/-- **The Dirichlet condition on the axis.** For a field `u` that is equivariant under the
rotations about the axis, the polar and the azimuthal component vanish at `θ = 0`:
`u_k(r, 0, φ) = 0` for the components `k` with the sign `s_k = -1` in
`inner_frame_neg_of_isEquivariantUnderAxisRotation`. An odd function vanishes at `0`. -/
theorem inner_frame_zero_eq_zero_of_isEquivariantUnderAxisRotation {u : ℝ^3 → ℝ^3}
    (hu : IsEquivariantUnderAxisRotation u) (r φ : ℝ) {k : Fin 3}
    (hk : (![1, -1, -1] : Fin 3 → ℝ) k = -1) : ⟪frame 0 φ k, u (point r 0 φ)⟫ = 0 := by
  have hrefl : ∀ θ, ⟪frame (0 - θ) φ k, u (point r (0 - θ) φ)⟫ =
      -⟪frame θ φ k, u (point r θ φ)⟫ := by
    intro θ
    rw [zero_sub, inner_frame_neg_of_isEquivariantUnderAxisRotation hu r θ φ k, hk, neg_one_mul]
  have h := PDE.Analysis.apply_half_eq_zero_of_reflection_neg
    (h := fun θ ↦ ⟪frame θ φ k, u (point r θ φ)⟫) (a := 0) hrefl
  rwa [zero_div] at h

/-- **The Neumann condition on the axis.** For a field `u` that is equivariant under the
rotations about the axis, the derivative in `θ` of the radial component vanishes at `θ = 0`:
`∂_θ u_k(r, 0, φ) = 0` for the component `k` with the sign `s_k = 1`. The derivative of an even
function vanishes at `0`. No differentiability is assumed. -/
theorem deriv_inner_frame_zero_eq_zero_of_isEquivariantUnderAxisRotation {u : ℝ^3 → ℝ^3}
    (hu : IsEquivariantUnderAxisRotation u) (r φ : ℝ) {k : Fin 3}
    (hk : (![1, -1, -1] : Fin 3 → ℝ) k = 1) :
    deriv (fun θ ↦ ⟪frame θ φ k, u (point r θ φ)⟫) 0 = 0 := by
  have hrefl : ∀ θ, ⟪frame (0 - θ) φ k, u (point r (0 - θ) φ)⟫ =
      ⟪frame θ φ k, u (point r θ φ)⟫ := by
    intro θ
    rw [zero_sub, inner_frame_neg_of_isEquivariantUnderAxisRotation hu r θ φ k, hk, one_mul]
  have h := PDE.Analysis.deriv_eq_zero_of_forall_sub_eq
    (f := fun θ ↦ ⟪frame θ φ k, u (point r θ φ)⟫) (a := 0) hrefl
  rwa [zero_div] at h

/-- **The Neumann condition on the axis for a scalar.** For a real function `P` that is
invariant under the rotations about the axis, `∂_θ P(r, 0, φ) = 0`. No differentiability is
assumed. -/
theorem deriv_comp_point_zero_of_isInvariantUnderAxisRotation {P : ℝ^3 → ℝ}
    (hP : IsInvariantUnderAxisRotation P) (r φ : ℝ) :
    deriv (fun θ ↦ P (point r θ φ)) 0 = 0 := by
  have hrefl : ∀ θ, P (point r (0 - θ) φ) = P (point r θ φ) := by
    intro θ
    rw [zero_sub, comp_point_neg_polar_of_isInvariantUnderAxisRotation hP]
  have h := PDE.Analysis.deriv_eq_zero_of_forall_sub_eq
    (f := fun θ ↦ P (point r θ φ)) (a := 0) hrefl
  rwa [zero_div] at h

/-- **An axisymmetric field from its components on one meridian.** A field `u` that is
equivariant under the rotations about the axis is, at every spherical point, the frame vector of
its components on the meridian of azimuth zero. The components do not depend on the azimuth
(`inner_frame_of_isEquivariantUnderAxisRotation`), and the frame is a basis. -/
theorem apply_point_eq_frameVector_of_isEquivariantUnderAxisRotation {u : ℝ^3 → ℝ^3}
    (hu : IsEquivariantUnderAxisRotation u) (r θ φ : ℝ) :
    u (point r θ φ) = frameVector θ φ fun k ↦ ⟪frame θ 0 k, u (point r θ 0)⟫ := by
  refine ext_frame (θ := θ) (φ := φ) fun k ↦ ?_
  rw [inner_frame_frameVector, inner_frame_of_isEquivariantUnderAxisRotation hu]

/-! ### The reflection `θ ↦ π - θ`: the component law and the conditions at `θ = π/2` -/

/-- **From the component law to the reflection law.** If the components of `u` at the polar
angle `π - θ` are `ε`, `-ε`, `ε` times those at `θ`, for all `(r, θ, φ)`, then
`u (σ x) = ε σ (u x)` at every point `x`, for the equatorial reflection `σ`. Every point is a
spherical point, `σ` takes it to the point at `π - θ`, and two vectors with the same components
in the frame at `(π - θ, φ)` are equal. The converse is `inner_frame_pi_sub_of_reflection`. -/
theorem reflection_of_inner_frame_pi_sub {u : ℝ^3 → ℝ^3} {ε : ℝ}
    (hu : ∀ r θ φ k, ⟪frame (π - θ) φ k, u (point r (π - θ) φ)⟫ =
      ε * (![1, -1, 1] : Fin 3 → ℝ) k * ⟪frame θ φ k, u (point r θ φ)⟫) (x : ℝ^3) :
    u (equatorialReflection x) = ε • equatorialReflection (u x) := by
  obtain ⟨r, θ, φ, rfl⟩ := exists_point_eq x
  have hpt : equatorialReflection (point r θ φ) = point r (π - θ) φ := (point_pi_sub r θ φ).symm
  rw [hpt]
  refine ext_frame (θ := π - θ) (φ := φ) fun k ↦ ?_
  rw [hu r θ φ k, frame_pi_sub_eq, real_inner_smul_left, real_inner_smul_right,
    LinearIsometryEquiv.inner_map_map]
  ring

/-- **The reflection law in components.** For the equatorial reflection `σ` and a real `ε`,
`u (σ x) = ε σ (u x)` at every point if and only if
`u_k(r, π - θ, φ) = ε s_k u_k(r, θ, φ)` for all `(r, θ, φ)` and `k`, with `s = (1, -1, 1)`. With
`ε = 1` this is evenness in `z`, with `ε = -1` oddness. No axisymmetry is needed. -/
theorem reflection_iff_inner_frame_pi_sub {u : ℝ^3 → ℝ^3} {ε : ℝ} :
    (∀ x, u (equatorialReflection x) = ε • equatorialReflection (u x)) ↔
      ∀ r θ φ k, ⟪frame (π - θ) φ k, u (point r (π - θ) φ)⟫ =
        ε * (![1, -1, 1] : Fin 3 → ℝ) k * ⟪frame θ φ k, u (point r θ φ)⟫ :=
  ⟨fun h r θ φ k ↦ inner_frame_pi_sub_of_reflection h r θ φ k,
    fun h x ↦ reflection_of_inner_frame_pi_sub h x⟩

/-- **The Dirichlet condition on the equator.** Let `u (σ x) = ε σ (u x)` for the equatorial
reflection `σ`. A component `k` with `ε s_k = -1`, where `s = (1, -1, 1)`, vanishes at
`θ = π/2`: `u_k(r, π/2, φ) = 0`. For `ε = 1` this is the polar component, for `ε = -1` the
radial and the azimuthal component. -/
theorem inner_frame_pi_div_two_eq_zero_of_reflection {u : ℝ^3 → ℝ^3} {ε : ℝ}
    (hu : ∀ x, u (equatorialReflection x) = ε • equatorialReflection (u x)) (r φ : ℝ)
    {k : Fin 3} (hk : ε * (![1, -1, 1] : Fin 3 → ℝ) k = -1) :
    ⟪frame (π / 2) φ k, u (point r (π / 2) φ)⟫ = 0 := by
  have hrefl : ∀ θ, ⟪frame (π - θ) φ k, u (point r (π - θ) φ)⟫ =
      -⟪frame θ φ k, u (point r θ φ)⟫ := by
    intro θ
    rw [inner_frame_pi_sub_of_reflection hu r θ φ k, hk, neg_one_mul]
  exact PDE.Analysis.apply_half_eq_zero_of_reflection_neg
    (h := fun θ ↦ ⟪frame θ φ k, u (point r θ φ)⟫) (a := π) hrefl

/-- **The Neumann condition on the equator.** Let `u (σ x) = ε σ (u x)` for the equatorial
reflection `σ`. For a component `k` with `ε s_k = 1`, where `s = (1, -1, 1)`, the derivative in
`θ` vanishes at `θ = π/2`: `∂_θ u_k(r, π/2, φ) = 0`. For `ε = 1` these are the radial and the
azimuthal component, for `ε = -1` the polar component. No differentiability is assumed. -/
theorem deriv_inner_frame_pi_div_two_eq_zero_of_reflection {u : ℝ^3 → ℝ^3} {ε : ℝ}
    (hu : ∀ x, u (equatorialReflection x) = ε • equatorialReflection (u x)) (r φ : ℝ)
    {k : Fin 3} (hk : ε * (![1, -1, 1] : Fin 3 → ℝ) k = 1) :
    deriv (fun θ ↦ ⟪frame θ φ k, u (point r θ φ)⟫) (π / 2) = 0 := by
  have hrefl : ∀ θ, ⟪frame (π - θ) φ k, u (point r (π - θ) φ)⟫ =
      ⟪frame θ φ k, u (point r θ φ)⟫ := by
    intro θ
    rw [inner_frame_pi_sub_of_reflection hu r θ φ k, hk, one_mul]
  exact PDE.Analysis.deriv_eq_zero_of_forall_sub_eq
    (f := fun θ ↦ ⟪frame θ φ k, u (point r θ φ)⟫) (a := π) hrefl

/-- **A scalar that is odd in `z` vanishes on the equator.** If `q (σ x) = -q x` for the
equatorial reflection `σ`, then `q(r, π/2, φ) = 0`. -/
theorem comp_point_pi_div_two_eq_zero_of_reflection {q : ℝ^3 → ℝ}
    (hq : ∀ x, q (equatorialReflection x) = -q x) (r φ : ℝ) : q (point r (π / 2) φ) = 0 := by
  have hrefl : ∀ θ, q (point r (π - θ) φ) = -q (point r θ φ) := by
    intro θ
    have hpt : point r (π - θ) φ = equatorialReflection (point r θ φ) := point_pi_sub r θ φ
    rw [hpt, hq]
  exact PDE.Analysis.apply_half_eq_zero_of_reflection_neg
    (h := fun θ ↦ q (point r θ φ)) (a := π) hrefl

/-- **The Neumann condition on the equator for a scalar that is even in `z`.** If
`P (σ x) = P x` for the equatorial reflection `σ`, then `∂_θ P(r, π/2, φ) = 0`. No
differentiability is assumed. -/
theorem deriv_comp_point_pi_div_two_eq_zero_of_reflection {P : ℝ^3 → ℝ}
    (hP : ∀ x, P (equatorialReflection x) = P x) (r φ : ℝ) :
    deriv (fun θ ↦ P (point r θ φ)) (π / 2) = 0 := by
  have hrefl : ∀ θ, P (point r (π - θ) φ) = P (point r θ φ) := by
    intro θ
    have hpt : point r (π - θ) φ = equatorialReflection (point r θ φ) := point_pi_sub r θ φ
    rw [hpt, hP]
  exact PDE.Analysis.deriv_eq_zero_of_forall_sub_eq
    (f := fun θ ↦ P (point r θ φ)) (a := π) hrefl

/-! ### The origin -/

/-- The radial component of the axis direction `e_z` is `cos θ`. -/
theorem inner_radialFrame_single_two (θ φ : ℝ) :
    ⟪radialFrame θ φ, EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟫ = cos θ := by
  simp [EuclideanSpace.inner_single_right, radialFrame]

/-- The polar component of the axis direction `e_z` is `-sin θ`. -/
theorem inner_polarFrame_single_two (θ φ : ℝ) :
    ⟪polarFrame θ φ, EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟫ = -sin θ := by
  simp [EuclideanSpace.inner_single_right, polarFrame]

/-- The azimuthal component of the axis direction `e_z` is `0`. -/
theorem inner_azimuthalFrame_single_two (φ : ℝ) :
    ⟪azimuthalFrame φ, EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟫ = 0 := by
  simp [EuclideanSpace.inner_single_right, azimuthalFrame]

/-- **The components at the origin of a field that points along the axis there.** If
`u 0 = C e_z`, then in the frame at any angles `(θ, φ)` the components of `u` at the radius `0`
are `C (cos θ, -sin θ, 0)`. The spherical point of radius `0` is the origin for every pair of
angles, and the components are those of `e_z`. -/
theorem inner_frame_point_zero_of_apply_zero {u : ℝ^3 → ℝ^3} {C : ℝ}
    (h0 : u 0 = C • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (θ φ : ℝ) :
    ⟪radialFrame θ φ, u (point 0 θ φ)⟫ = C * cos θ ∧
      ⟪polarFrame θ φ, u (point 0 θ φ)⟫ = -(C * sin θ) ∧
      ⟪azimuthalFrame φ, u (point 0 θ φ)⟫ = 0 := by
  have hp : point 0 θ φ = 0 := zero_smul ℝ _
  rw [hp, h0, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    inner_radialFrame_single_two, inner_polarFrame_single_two, inner_azimuthalFrame_single_two,
    mul_neg, mul_zero]
  exact ⟨rfl, rfl, rfl⟩

/-- **The components along a ray are continuous at the radius zero.** If `u` is continuous at
the origin, then for fixed angles `r ↦ u_k(r, θ, φ)` is continuous at `r = 0`. So the value at
`r = 0`, which `inner_frame_point_zero_of_apply_zero` computes, is the limit of the components
as `r → 0`. -/
theorem continuousAt_inner_frame_point_radius {u : ℝ^3 → ℝ^3} (hu : ContinuousAt u 0)
    (θ φ : ℝ) (k : Fin 3) : ContinuousAt (fun r ↦ ⟪frame θ φ k, u (point r θ φ)⟫) 0 := by
  have hp : Continuous fun r : ℝ ↦ r • radialFrame θ φ := continuous_id.smul continuous_const
  have hu' : ContinuousAt u ((0 : ℝ) • radialFrame θ φ) := by
    rw [zero_smul]
    exact hu
  exact continuousAt_const.inner
    (ContinuousAt.comp (g := u) (f := fun r : ℝ ↦ r • radialFrame θ φ) (x := (0 : ℝ)) hu'
      hp.continuousAt)

/-- **The Neumann condition at the origin for a scalar that is axisymmetric and even in `z`.**
If `P` is invariant under the rotations about the axis and under the equatorial reflection, then
`P (-x) = P x`, so `r ↦ P(r, θ, φ)` is even and `∂_r P(0, θ, φ) = 0`. No differentiability is
assumed. -/
theorem deriv_comp_point_radius_zero_of_reflection {P : ℝ^3 → ℝ}
    (hP : IsInvariantUnderAxisRotation P) (hσ : ∀ x, P (equatorialReflection x) = P x)
    (θ φ : ℝ) : deriv (fun r ↦ P (point r θ φ)) 0 = 0 := by
  have hrefl : ∀ r, P (point (0 - r) θ φ) = P (point r θ φ) := by
    intro r
    rw [zero_sub, point_neg_radius, ← equatorialReflection_axisRotation_pi, hσ, hP]
  have h := PDE.Analysis.deriv_eq_zero_of_forall_sub_eq
    (f := fun r ↦ P (point r θ φ)) (a := 0) hrefl
  rwa [zero_div] at h

end Spherical

end PDE.CoordinateSystems
