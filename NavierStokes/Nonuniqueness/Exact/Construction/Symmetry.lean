/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Construction.AppendixD
public import Upstream.PDEAtlas.CoordinateSystems.Spherical.HomogeneousDivergence
public import Upstream.PDEAtlas.CoordinateSystems.Spherical.MeridianParity
public import Upstream.PDEAtlas.Analysis.LinearAlgebra.InvolutionEigenvector
public import PDE.FDeriv.Axisymmetric.SphericalSymmetry
public import PDE.Fluid.NavierStokes.Nonuniqueness.Symmetry.Operators
public import PDE.Fluid.NavierStokes.Stationary.Linearization
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import PDE.Fluid.Stokes.Ball.Normalization
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Section 5.2: axisymmetry, parity and boundary conditions

## Motivation

Section 5.2 of arXiv:2509.25116v3 (pp. 49-50) fixes the symmetry class of the computation: the
profile `(Ũ, P̃)` is axisymmetric and even in `z`, the eigenpair `(ṽ, q̃)` is axisymmetric and
odd in `z`. It lists the conditions that the spherical components then satisfy on the boundary
of the quadrant `r ≥ 0`, `0 ≤ θ ≤ π/2`, and the condition (5.5) on the far-field datum. Are the
two printed definitions of the parity the same, and do the printed conditions follow from the
symmetry?

## The idea

Even in `z` means `u (σ x) = σ (u x)` for the reflection `σ (x, y, z) = (x, y, -z)`, and odd
means `u (σ x) = -σ (u x)`. The reflection takes the polar angle `θ` to `π - θ`, the radial and
azimuthal unit vectors to themselves and the polar unit vector to its negative. So the
components obey the printed laws under `θ ↦ π - θ`, and conversely, because every point is a
spherical point.

The conditions at `θ = 0` hold for every axisymmetric field: continued to negative `θ`, the
component `u_r` is even and `u_θ`, `u_φ` are odd, and a scalar is even. The conditions at
`θ = π/2` are the same argument for the reflection `θ ↦ π - θ`, whose centre is `π/2`. An odd
function vanishes at the centre and an even one has zero derivative there. At the origin an
axisymmetric field is a multiple of `e_z`, whose components are `(cos θ, -sin θ, 0)`: this is
(5.4). An even field has no `e_z` part, so it vanishes at the origin.

The derivatives in these statements are Mathlib's total derivatives. So the Neumann conditions
hold with no smoothness hypothesis. Where a component is differentiable, they are statements on
the classical derivative.

For (5.5) the field `A(x/|x|)/|x|` has the components `r⁻¹ A(θ)`, and the divergence in
spherical coordinates gives `(A_r + (sin θ)⁻¹ ∂_θ (A_θ sin θ)) / r²`.

## Main results

* `IsEvenInZ`, `IsOddInZ` (definitions of p. 49), `isEvenInZ_iff`, `isOddInZ_iff`: the vector
  form. Scope: all fields.
* `isEvenInZ_iff_spherical`, `isOddInZ_iff_spherical`: the Cartesian and the spherical
  definition agree. Scope: all fields, with no axisymmetry needed.
* `boundary_axis`, `boundary_axis_pressure`: the first bullet, `θ = 0`. Scope: all axisymmetric
  fields and scalars.
* `boundary_equator_even`, `boundary_equator_even_pressure`, `boundary_equator_odd`,
  `boundary_equator_odd_pressure`: the second bullet, `θ = π/2`. Scope: all even, respectively
  odd, fields and scalars.
* `boundary_origin_even`, `boundary_origin_pressure`, `boundary_origin_eigenpressure`,
  `boundary_origin`, `exists_boundary_origin`, `tendsto_sphericalComponents_origin`: the third
  bullet, `r = 0`, and (5.4). Scope: all axisymmetric fields of the stated parity. Continuity at the
  origin enters only in the limit.
* `farField_divergenceFree_iff`, `divergenceSph_homogeneousProfile`: (5.5) is the divergence-free
  condition (1.8) for an axisymmetric datum. Scope: all data with components that are `C¹` on
  `(0, π)`, at all points off the axis.
* `A0`, `A0_consistency`, `A0_pi_sub`, `farFieldA0`, `farFieldA0_point`, `isEvenInZ_farFieldA0`,
  `isEquivariantUnderAxisRotation_farFieldA0`, `divergence_farFieldA0`: the initial datum of
  p. 57. Scope: this one example.
* `IsClassicalEigenfunction`, `IsClassicalEigenfunction.reflect`,
  `isEvenInZ_or_isOddInZ_of_simple`: the remark of p. 50 on simple eigenvalues. Scope: all `C²`
  profiles that are even in `z`, classical eigenfunctions.
* `isOddInZ_zeroMode`, `sphericalComponents_zeroMode`: the constant field `e_z` of PDEAtlas is
  the field of (5.4) with `C = 1`.

## Relations

The general statements are in `PDE.CoordinateSystems.Spherical` (`MeridianParity`,
`HomogeneousDivergence`, `QuadrantIntegration`) and `PDE.Analysis` (`ReflectionDeriv`). The
swirl field and its symmetries are `PDE.FDeriv.Spherical.azimuthalField`,
`azimuthalField_equatorialReflection` and `divergence_azimuthalField_eq_zero`. The sectors of
level 8 are `IsEvenAxisymmetric` and `IsOddAxisymmetric`, which
`IsEvenAxisymmetric.of_isEquivariantUnderAxisRotation` and
`IsOddAxisymmetric.of_isEquivariantUnderAxisRotation` give from `isEvenInZ_iff` and
`isOddInZ_iff`. The component law of `isEvenInZ_iff_spherical` on the meridian of azimuth zero
is `SectorProfile 1` of `WeakForms`, and that of `isOddInZ_iff_spherical` is `SectorProfile (-1)`.
The remark of p. 50 that a simple eigenvalue has an even or an odd eigenvector is
`isEvenInZ_or_isOddInZ_of_simple`, for classical eigenfunctions, from
`PDE.Analysis.forall_apply_eq_or_forall_apply_eq_neg` and
`NavierStokes.Symmetry.stationaryVelocityLinearization_act` of PDEAtlas.

## What stays open

The fourth bullet, the far field `lim r Ũ(r, θ) = A(θ)` and `lim r ṽ(r, θ) = 0`, is a
requirement on the solution and not a consequence of the symmetry. Level 8 proves the first
limit for its candidates. The remark after (5.4), that modes `sin(mθ)`, `cos(mθ)` with `m ≥ 2`
at `r = 0` leave singular terms in the equation, is not formalized. The converse of the
bullets, that a profile on the quadrant with these conditions is the profile of a smooth field,
is not treated: it needs conditions on higher derivatives, which the paper does not print.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): Section 5.2, pp. 49-50, (1.8),
  p. 3, and Section 5.8, p. 57.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.Construction

open Set Real PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open PDE.Fluid.Stokes.Ball (zeroMode zeroMode_equatorialReflection)
open scoped RealInnerProductSpace Topology

/-! ### The two parities in `z` (p. 49) -/

/-- **Section 5.2, p. 49: even in `z`.** "In the Euclidean coordinates, a vector field
`(u_x, u_y, u_z)` is even in `z` if `u_x(x, y, -z) = u_x(x, y, z)`,
`u_y(x, y, -z) = u_y(x, y, z)`, `u_z(x, y, -z) = -u_z(x, y, z)`." The point `(x, y, -z)` is
`equatorialReflection x`. -/
def IsEvenInZ (u : ℝ^3 → ℝ^3) : Prop :=
  ∀ x : ℝ^3, u (equatorialReflection x) 0 = u x 0 ∧ u (equatorialReflection x) 1 = u x 1 ∧
    u (equatorialReflection x) 2 = -u x 2

/-- **Section 5.2, p. 50: odd in `z`.** "The definition of odd in `z` is the opposite": the
horizontal components are odd functions of `z` and the vertical component is even. -/
def IsOddInZ (u : ℝ^3 → ℝ^3) : Prop :=
  ∀ x : ℝ^3, u (equatorialReflection x) 0 = -u x 0 ∧ u (equatorialReflection x) 1 = -u x 1 ∧
    u (equatorialReflection x) 2 = u x 2

/-- A vector equation `a = ε • σ b`, with `σ` the reflection in the plane `z = 0`, is the three
coordinate equations `a_x = ε b_x`, `a_y = ε b_y`, `a_z = -ε b_z`. -/
private theorem eq_smul_equatorialReflection_iff (ε : ℝ) (a b : ℝ^3) :
    a = ε • equatorialReflection b ↔ a 0 = ε * b 0 ∧ a 1 = ε * b 1 ∧ a 2 = -(ε * b 2) := by
  constructor
  · intro h
    have h0 := congrArg (fun w : ℝ^3 ↦ w 0) h
    have h1 := congrArg (fun w : ℝ^3 ↦ w 1) h
    have h2 := congrArg (fun w : ℝ^3 ↦ w 2) h
    simp only [PiLp.smul_apply, smul_eq_mul, equatorialReflection_apply_zero,
      equatorialReflection_apply_one, equatorialReflection_apply_two, mul_neg] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨h0, h1, h2⟩
    ext i
    fin_cases i <;> simp [h0, h1, h2]

/-- A field is even in `z` exactly when it commutes with the reflection `σ` in the plane
`z = 0`: `u (σ x) = σ (u x)`. This is the definition of p. 49 read as one vector equation. -/
theorem isEvenInZ_iff {u : ℝ^3 → ℝ^3} :
    IsEvenInZ u ↔ ∀ x, u (equatorialReflection x) = equatorialReflection (u x) := by
  refine forall_congr' fun x ↦ ?_
  rw [← one_smul ℝ (equatorialReflection (u x)), eq_smul_equatorialReflection_iff]
  simp only [one_mul]

/-- A field is odd in `z` exactly when `u (σ x) = -σ (u x)` for the reflection `σ` in the plane
`z = 0`. -/
theorem isOddInZ_iff {u : ℝ^3 → ℝ^3} :
    IsOddInZ u ↔ ∀ x, u (equatorialReflection x) = -equatorialReflection (u x) := by
  refine forall_congr' fun x ↦ ?_
  rw [← neg_one_smul ℝ (equatorialReflection (u x)), eq_smul_equatorialReflection_iff]
  simp only [neg_mul, one_mul, neg_neg]

/-- An even field obeys the reflection law with the sign `1`, the form in which the general
statements of `PDE.CoordinateSystems.Spherical` take it. -/
theorem IsEvenInZ.reflection {u : ℝ^3 → ℝ^3} (h : IsEvenInZ u) (x : ℝ^3) :
    u (equatorialReflection x) = (1 : ℝ) • equatorialReflection (u x) := by
  rw [one_smul]
  exact isEvenInZ_iff.mp h x

/-- An odd field obeys the reflection law with the sign `-1`. -/
theorem IsOddInZ.reflection {u : ℝ^3 → ℝ^3} (h : IsOddInZ u) (x : ℝ^3) :
    u (equatorialReflection x) = (-1 : ℝ) • equatorialReflection (u x) := by
  rw [neg_smul, one_smul]
  exact isOddInZ_iff.mp h x

/-! ### Spherical components and the spherical form of the parity (p. 50) -/

/-- **The spherical components of a field.** `sphericalComponents u r θ φ k` is the component
of `u` at the spherical point `(r, θ, φ)` along the radial (`k = 0`), polar (`k = 1`) or
azimuthal (`k = 2`) unit vector: the paper's `u_r`, `u_θ`, `u_φ`. It is defined for all real
`r`, `θ`, `φ`. For an axisymmetric field it does not depend on `φ`, and the paper's profile
`ũ(r, θ)` is `sphericalComponents u r θ 0`. -/
def sphericalComponents (u : ℝ^3 → ℝ^3) (r θ φ : ℝ) (k : Fin 3) : ℝ :=
  ⟪frame θ φ k, u (point r θ φ)⟫

/-- The component `0` is the radial component `u_r`. -/
theorem sphericalComponents_zero (u : ℝ^3 → ℝ^3) (r θ φ : ℝ) :
    sphericalComponents u r θ φ 0 = ⟪radialFrame θ φ, u (point r θ φ)⟫ :=
  rfl

/-- The component `1` is the polar component `u_θ`. -/
theorem sphericalComponents_one (u : ℝ^3 → ℝ^3) (r θ φ : ℝ) :
    sphericalComponents u r θ φ 1 = ⟪polarFrame θ φ, u (point r θ φ)⟫ :=
  rfl

/-- The component `2` is the azimuthal component `u_φ`. -/
theorem sphericalComponents_two (u : ℝ^3 → ℝ^3) (r θ φ : ℝ) :
    sphericalComponents u r θ φ 2 = ⟪azimuthalFrame φ, u (point r θ φ)⟫ :=
  rfl

/-- An axisymmetric field is determined by its profile: at every spherical point it is the
vector with the components `sphericalComponents u r θ 0` in the frame at `(θ, φ)`. So
`axisymmetricField (fun r θ ↦ sphericalComponents u r θ 0)` is `u` off the axis
(`eqOn_axisymmetricField`). -/
theorem apply_point_eq_frameVector_sphericalComponents {u : ℝ^3 → ℝ^3}
    (hu : IsEquivariantUnderAxisRotation u) (r θ φ : ℝ) :
    u (point r θ φ) = frameVector θ φ (sphericalComponents u r θ 0) :=
  apply_point_eq_frameVector_of_isEquivariantUnderAxisRotation hu r θ φ

/-- **Section 5.2, p. 50: even in `z`, in spherical coordinates.** "In spherical coordinates
`(r, θ, φ)`, the reflection `z ↦ -z` corresponds to `θ ↦ π - θ`. The condition of being even in
`z` then reads `u_r(r, π - θ, φ) = u_r(r, θ, φ)`, `u_φ(r, π - θ, φ) = u_φ(r, θ, φ)`,
`u_θ(r, π - θ, φ) = -u_θ(r, θ, φ)`."

The Cartesian definition of p. 49 holds if and only if these three identities hold for all real
`r`, `θ`, `φ`. No axisymmetry is needed. The proof is
`PDE.CoordinateSystems.Spherical.reflection_iff_inner_frame_pi_sub` with the sign `1`. -/
theorem isEvenInZ_iff_spherical {u : ℝ^3 → ℝ^3} :
    IsEvenInZ u ↔ ∀ r θ φ : ℝ,
      sphericalComponents u r (π - θ) φ 0 = sphericalComponents u r θ φ 0 ∧
      sphericalComponents u r (π - θ) φ 2 = sphericalComponents u r θ φ 2 ∧
      sphericalComponents u r (π - θ) φ 1 = -sphericalComponents u r θ φ 1 := by
  constructor
  · intro h r θ φ
    have hc := inner_frame_pi_sub_of_reflection h.reflection r θ φ
    exact ⟨by simpa [sphericalComponents] using hc 0, by simpa [sphericalComponents] using hc 2,
      by simpa [sphericalComponents] using hc 1⟩
  · intro h
    refine isEvenInZ_iff.mpr fun x ↦ ?_
    rw [← one_smul ℝ (equatorialReflection (u x))]
    refine reflection_of_inner_frame_pi_sub (fun r θ φ k ↦ ?_) x
    obtain ⟨h0, h2, h1⟩ := h r θ φ
    fin_cases k
    · simpa [sphericalComponents] using h0
    · simpa [sphericalComponents] using h1
    · simpa [sphericalComponents] using h2

/-- **Section 5.2, p. 50: odd in `z`, in spherical coordinates.** "The definition of odd in `z`
is the opposite": `u_r(r, π - θ, φ) = -u_r(r, θ, φ)`, `u_φ(r, π - θ, φ) = -u_φ(r, θ, φ)`,
`u_θ(r, π - θ, φ) = u_θ(r, θ, φ)`. The Cartesian definition holds if and only if these three
identities hold for all real `r`, `θ`, `φ`. -/
theorem isOddInZ_iff_spherical {u : ℝ^3 → ℝ^3} :
    IsOddInZ u ↔ ∀ r θ φ : ℝ,
      sphericalComponents u r (π - θ) φ 0 = -sphericalComponents u r θ φ 0 ∧
      sphericalComponents u r (π - θ) φ 2 = -sphericalComponents u r θ φ 2 ∧
      sphericalComponents u r (π - θ) φ 1 = sphericalComponents u r θ φ 1 := by
  constructor
  · intro h r θ φ
    have hc := inner_frame_pi_sub_of_reflection h.reflection r θ φ
    exact ⟨by simpa [sphericalComponents] using hc 0, by simpa [sphericalComponents] using hc 2,
      by simpa [sphericalComponents] using hc 1⟩
  · intro h
    refine isOddInZ_iff.mpr fun x ↦ ?_
    rw [← neg_one_smul ℝ (equatorialReflection (u x))]
    refine reflection_of_inner_frame_pi_sub (fun r θ φ k ↦ ?_) x
    obtain ⟨h0, h2, h1⟩ := h r θ φ
    fin_cases k
    · simpa [sphericalComponents] using h0
    · simpa [sphericalComponents] using h1
    · simpa [sphericalComponents] using h2

/-! ### The boundary conditions at `θ = 0` (first bullet, p. 50) -/

/-- **Section 5.2, first bullet (p. 50): the axis `θ = 0`.** "we impose a Dirichlet zero
condition on the `ρ` and `φ` components of the velocity field and a Neumann zero condition on
the `z` component and the pressure. This implies `Ũ_θ(r, 0) = Ũ_φ(r, 0) = 0` and
`∂_θ Ũ_r(r, 0) = ∂_θ P̃(r, 0) = 0`. Likewise, `ṽ_θ(r, 0) = ṽ_φ(r, 0) = 0` and
`∂_θ ṽ_r(r, 0) = ∂_θ q̃(r, 0) = 0`."

For every field `u` that is equivariant under the rotations about the axis and every real `r`:
`u_θ(r, 0) = 0`, `u_φ(r, 0) = 0` and `∂_θ u_r(r, 0) = 0`. So the conditions are not imposed:
they hold for every axisymmetric field, for `Ũ` and for `ṽ` alike. The derivative is the total
derivative, so no smoothness is assumed. Continued to negative `θ`, `u_r` is even and `u_θ`,
`u_φ` are odd. -/
theorem boundary_axis {u : ℝ^3 → ℝ^3} (hu : IsEquivariantUnderAxisRotation u) (r : ℝ) :
    sphericalComponents u r 0 0 1 = 0 ∧ sphericalComponents u r 0 0 2 = 0 ∧
      deriv (fun θ ↦ sphericalComponents u r θ 0 0) 0 = 0 :=
  ⟨inner_frame_zero_eq_zero_of_isEquivariantUnderAxisRotation hu r 0 (k := 1) (by simp),
    inner_frame_zero_eq_zero_of_isEquivariantUnderAxisRotation hu r 0 (k := 2) (by simp),
    deriv_inner_frame_zero_eq_zero_of_isEquivariantUnderAxisRotation hu r 0 (k := 0) (by simp)⟩

/-- **Section 5.2, first bullet (p. 50): the pressure on the axis.** "`∂_θ P̃(r, 0) = 0`" and
"`∂_θ q̃(r, 0) = 0`": for every scalar that is invariant under the rotations about the axis. -/
theorem boundary_axis_pressure {P : ℝ^3 → ℝ} (hP : IsInvariantUnderAxisRotation P) (r : ℝ) :
    deriv (fun θ ↦ P (point r θ 0)) 0 = 0 :=
  deriv_comp_point_zero_of_isInvariantUnderAxisRotation hP r 0

/-! ### The boundary conditions at `θ = π/2` (second bullet, p. 50) -/

/-- **Section 5.2, second bullet (p. 50): the equator, even symmetry.** "At `θ = π/2`, which
corresponds to `z = 0`, we have `e_r = e_ρ` and `e_θ = -e_z`, implying
`∂_θ Ũ_r(r, π/2) = Ũ_θ(r, π/2) = ∂_θ Ũ_φ(r, π/2) = ∂_θ P̃(r, π/2) = 0` by even symmetry."

For every field `u` that is even in `z` and every real `r`. The components `u_r`, `u_φ` are even
under `θ ↦ π - θ` and `u_θ` is odd, and `π/2` is the centre of this reflection. -/
theorem boundary_equator_even {u : ℝ^3 → ℝ^3} (hu : IsEvenInZ u) (r : ℝ) :
    deriv (fun θ ↦ sphericalComponents u r θ 0 0) (π / 2) = 0 ∧
      sphericalComponents u r (π / 2) 0 1 = 0 ∧
      deriv (fun θ ↦ sphericalComponents u r θ 0 2) (π / 2) = 0 :=
  ⟨deriv_inner_frame_pi_div_two_eq_zero_of_reflection hu.reflection r 0 (k := 0) (by simp),
    inner_frame_pi_div_two_eq_zero_of_reflection hu.reflection r 0 (k := 1) (by simp),
    deriv_inner_frame_pi_div_two_eq_zero_of_reflection hu.reflection r 0 (k := 2) (by simp)⟩

/-- **Section 5.2, second bullet (p. 50): the pressure on the equator.**
"`∂_θ P̃(r, π/2) = 0` by even symmetry", for every scalar with `P(x, y, -z) = P(x, y, z)`. -/
theorem boundary_equator_even_pressure {P : ℝ^3 → ℝ}
    (hP : ∀ x, P (equatorialReflection x) = P x) (r : ℝ) :
    deriv (fun θ ↦ P (point r θ 0)) (π / 2) = 0 :=
  deriv_comp_point_pi_div_two_eq_zero_of_reflection hP r 0

/-- **Section 5.2, second bullet (p. 50): the equator, odd symmetry.** "Conversely, by odd
symmetry, we have `ṽ_r(r, π/2) = ∂_θ ṽ_θ(r, π/2) = ṽ_φ(r, π/2) = q̃(r, π/2) = 0`."

For every field `v` that is odd in `z` and every real `r`. -/
theorem boundary_equator_odd {v : ℝ^3 → ℝ^3} (hv : IsOddInZ v) (r : ℝ) :
    sphericalComponents v r (π / 2) 0 0 = 0 ∧
      deriv (fun θ ↦ sphericalComponents v r θ 0 1) (π / 2) = 0 ∧
      sphericalComponents v r (π / 2) 0 2 = 0 :=
  ⟨inner_frame_pi_div_two_eq_zero_of_reflection hv.reflection r 0 (k := 0) (by simp),
    deriv_inner_frame_pi_div_two_eq_zero_of_reflection hv.reflection r 0 (k := 1) (by simp),
    inner_frame_pi_div_two_eq_zero_of_reflection hv.reflection r 0 (k := 2) (by simp)⟩

/-- **Section 5.2, second bullet (p. 50): the eigenpressure on the equator.**
"`q̃(r, π/2) = 0`" by odd symmetry, for every scalar with `q(x, y, -z) = -q(x, y, z)`. -/
theorem boundary_equator_odd_pressure {q : ℝ^3 → ℝ}
    (hq : ∀ x, q (equatorialReflection x) = -q x) (r : ℝ) : q (point r (π / 2) 0) = 0 :=
  comp_point_pi_div_two_eq_zero_of_reflection hq r 0

/-! ### The boundary conditions at `r = 0` and (5.4) (third bullet, p. 50) -/

/-- **Section 5.2, third bullet (p. 50): the profile at the origin.** "At `r = 0`, which
corresponds to the origin in the cylindrical coordinates, the even symmetry in `z` and the
Dirichlet zero condition in `ρ` directly lead to `Ũ(0, θ) = (0, 0, 0)`."

For every field that is equivariant under the rotations about the axis and even in `z`, all
three components vanish at `r = 0`, for every `θ`: the field vanishes at the origin. No
continuity is assumed. -/
theorem boundary_origin_even {u : ℝ^3 → ℝ^3} (hax : IsEquivariantUnderAxisRotation u)
    (hu : IsEvenInZ u) (θ : ℝ) (k : Fin 3) : sphericalComponents u 0 θ 0 k = 0 := by
  have h0 : u 0 = 0 :=
    apply_zero_eq_zero_of_isEquivariantUnderAxisRotation_of_reflection hax (isEvenInZ_iff.mp hu)
  have hp : point 0 θ 0 = 0 := zero_smul ℝ _
  rw [sphericalComponents, hp, h0, inner_zero_right]

/-- **Section 5.2, third bullet (p. 50): the pressure at the origin.** "Similarly, we impose
`∂_r P̃(0, θ) = 0`". For a scalar that is invariant under the rotations about the axis and even
in `z` this holds for every `θ`: such a scalar is even under `x ↦ -x`, so it is an even function
of the signed radius along every line through the origin. The derivative is the total
derivative. -/
theorem boundary_origin_pressure {P : ℝ^3 → ℝ} (hP : IsInvariantUnderAxisRotation P)
    (hσ : ∀ x, P (equatorialReflection x) = P x) (θ : ℝ) :
    deriv (fun r ↦ P (point r θ 0)) 0 = 0 :=
  deriv_comp_point_radius_zero_of_reflection hP hσ θ 0

/-- **Section 5.2, third bullet (p. 50): the eigenpressure at the origin.** "and
`q̃(0, θ) = 0`", for every scalar that is odd in `z`: the origin is fixed by the reflection. -/
theorem boundary_origin_eigenpressure {q : ℝ^3 → ℝ}
    (hq : ∀ x, q (equatorialReflection x) = -q x) (θ : ℝ) : q (point 0 θ 0) = 0 := by
  have hp : point 0 θ 0 = 0 := zero_smul ℝ _
  have h := hq 0
  rw [map_zero] at h
  rw [hp]
  linarith

/-- **(5.4), p. 50.** "since at the origin in cylindrical coordinates, `ṽ` must align with the
direction `e_z`, we know that `ṽ` takes the following form for a constant `C`:
`ṽ = C (cos θ, -sin θ, 0)`."

For every field `v` that is equivariant under the rotations about the axis, the components at
`r = 0` are `C (cos θ, -sin θ, 0)` for every `θ`, with `C = (v 0)₃` the third Cartesian
coordinate of the value at the origin. The value at the origin is fixed by the half turn about
the axis, so it is `C e_z`, and the components of `e_z` are `(cos θ, -sin θ, 0)`. The parity is
not used. For a field that is even in `z` the constant is `0` (`boundary_origin_even`). -/
theorem boundary_origin {v : ℝ^3 → ℝ^3} (hv : IsEquivariantUnderAxisRotation v) (θ : ℝ) :
    sphericalComponents v 0 θ 0 0 = v 0 2 * cos θ ∧
      sphericalComponents v 0 θ 0 1 = -(v 0 2 * sin θ) ∧
      sphericalComponents v 0 θ 0 2 = 0 := by
  rw [sphericalComponents_zero, sphericalComponents_one, sphericalComponents_two]
  exact inner_frame_point_zero_of_apply_zero
    (apply_zero_eq_smul_single_of_isEquivariantUnderAxisRotation hv) θ 0

/-- **(5.4), p. 50, with the constant.** For every axisymmetric field `v` there is one constant
`C` with `ṽ(0, θ) = C (cos θ, -sin θ, 0)` for all `θ`. -/
theorem exists_boundary_origin {v : ℝ^3 → ℝ^3} (hv : IsEquivariantUnderAxisRotation v) :
    ∃ C : ℝ, ∀ θ : ℝ, sphericalComponents v 0 θ 0 0 = C * cos θ ∧
      sphericalComponents v 0 θ 0 1 = -(C * sin θ) ∧ sphericalComponents v 0 θ 0 2 = 0 :=
  ⟨v 0 2, fun θ ↦ boundary_origin hv θ⟩

/-- **(5.4) as a limit.** If the field `v` is continuous at the origin, its components at the
radius `r` tend to the components at `r = 0` as `r → 0⁺`, for fixed angles. So (5.4) is a
condition on the profile `ṽ(r, θ)`, `r > 0`, at the boundary `r = 0` of the quadrant. -/
theorem tendsto_sphericalComponents_origin {v : ℝ^3 → ℝ^3} (hv : ContinuousAt v 0) (θ φ : ℝ)
    (k : Fin 3) :
    Filter.Tendsto (fun r ↦ sphericalComponents v r θ φ k) (𝓝[>] 0)
      (𝓝 (sphericalComponents v 0 θ φ k)) :=
  (continuousAt_inner_frame_point_radius hv θ φ k).tendsto.mono_left nhdsWithin_le_nhds

/-- The constant field `e_z`, the zero mode of PDEAtlas, is odd in `z`. -/
theorem isOddInZ_zeroMode : IsOddInZ zeroMode :=
  isOddInZ_iff.mpr zeroMode_equatorialReflection

/-- **The zero mode is the field of (5.4) with `C = 1`.** The spherical components of the
constant field `e_z` are `(cos θ, -sin θ, 0)` at every spherical point. -/
theorem sphericalComponents_zeroMode (r θ φ : ℝ) :
    sphericalComponents zeroMode r θ φ 0 = cos θ ∧
      sphericalComponents zeroMode r θ φ 1 = -sin θ ∧
      sphericalComponents zeroMode r θ φ 2 = 0 := by
  rw [sphericalComponents_zero, sphericalComponents_one, sphericalComponents_two]
  exact ⟨inner_radialFrame_single_two θ φ, inner_polarFrame_single_two θ φ,
    inner_azimuthalFrame_single_two φ⟩

/-! ### The condition (5.5) on the far-field datum -/

/-- **(5.5), p. 50.** "Here, `A(θ)` satisfies the consistency condition derived from the
incompressibility constraint (1.8): `A_r(θ) + (1 / sin θ) ∂_θ (A_θ(θ) sin θ) = 0`."

Let `a = (A_r, A_θ, A_φ)` be the components of an axisymmetric datum, `C¹` on `(0, π)`. The
field `A(x/|x|) / |x|` of (1.8) is `axisymmetricField (homogeneousProfile a)`
(`axisymmetricField_homogeneousProfile`). It is divergence free at every point off the axis if
and only if (5.5) holds on `(0, π)`. The divergence is
`(A_r + (1 / sin θ) ∂_θ (A_θ sin θ)) / r²`
(`divergence_axisymmetricField_homogeneousProfile`). -/
theorem farField_divergenceFree_iff {a : ℝ → Fin 3 → ℝ} (ha : ∀ θ ∈ Ioo 0 π, ContDiffAt ℝ 1 a θ) :
    (∀ r θ φ, 0 < r → θ ∈ Ioo 0 π →
        PDE.divergence (axisymmetricField (homogeneousProfile a)) (point r θ φ) = 0) ↔
      ∀ θ ∈ Ioo 0 π, a θ 0 + 1 / sin θ * deriv (fun t ↦ a t 1 * sin t) θ = 0 := by
  simpa only [one_div] using forall_divergence_homogeneousProfile_eq_zero_iff ha

/-- **(5.5) and Appendix D.** The printed `div_sph` of Appendix D, applied to the components
`r⁻¹ A(θ)`, is the left side of (5.5) divided by `r²`. -/
theorem divergenceSph_homogeneousProfile {a : ℝ → Fin 3 → ℝ} {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Ioo 0 π) (ha : ContDiffAt ℝ 1 a θ) :
    divergenceSph (homogeneousProfile a) r θ =
      (a θ 0 + 1 / sin θ * deriv (fun t ↦ a t 1 * sin t) θ) / r ^ 2 := by
  rw [← divergence_eq_divergenceSph (φ := 0) hr hθ
      (contDiffAt_uncurry_homogeneousProfile hr.ne' ha),
    divergence_axisymmetricField_homogeneousProfile hr hθ 0 ha, one_div]

/-! ### The initial datum `A0` (p. 57) -/

/-- **Section 5.8, p. 57: the initial datum.** "We initialize the boundary condition by
`A0(θ) = (0, 0, 0.1 sin θ)`, which satisfies the prescribed symmetry and divergence-free
constraints." The components are `(A_r, A_θ, A_φ)`, and `0.1` is the rational `1/10`. -/
def A0 (θ : ℝ) : Fin 3 → ℝ :=
  ![0, 0, 1 / 10 * sin θ]

/-- **`A0` satisfies (5.5)** at every `θ`: its radial and polar components vanish. -/
theorem A0_consistency (θ : ℝ) : A0 θ 0 + 1 / sin θ * deriv (fun t ↦ A0 t 1 * sin t) θ = 0 := by
  have h1 : (fun t ↦ A0 t 1 * sin t) = fun _ ↦ (0 : ℝ) := by
    funext t
    simp [A0]
  rw [h1, deriv_const]
  simp [A0]

/-- **`A0` has the even symmetry**: under `θ ↦ π - θ` its components take the signs
`(1, -1, 1)` of an even field (`isEvenInZ_iff_spherical`). -/
theorem A0_pi_sub (θ : ℝ) (k : Fin 3) :
    A0 (π - θ) k = 1 * (![1, -1, 1] : Fin 3 → ℝ) k * A0 θ k := by
  fin_cases k <;> simp [A0, sin_pi_sub]

/-- The field `A0(x/|x|) / |x|` in Cartesian coordinates: the swirl
`(1/10) |x|⁻² (-x₂, x₁, 0)`, defined on the axis too. -/
def farFieldA0 : ℝ^3 → ℝ^3 :=
  PDE.FDeriv.Spherical.azimuthalField (fun r ↦ 1 / 10 * r⁻¹) fun _ ↦ 1

/-- At every spherical point of positive radius the field `farFieldA0` has the components
`r⁻¹ A0(θ)`. -/
theorem farFieldA0_point {r : ℝ} (hr : 0 < r) (θ φ : ℝ) :
    farFieldA0 (point r θ φ) = r⁻¹ • frameVector θ φ (A0 θ) := by
  have h0 : A0 θ 0 = 0 := rfl
  have h1 : A0 θ 1 = 0 := rfl
  have h2 : A0 θ 2 = 1 / 10 * sin θ := rfl
  rw [farFieldA0, azimuthalField_point hr, frameVector_apply, h0, h1, h2, zero_smul, zero_smul,
    zero_add, zero_add, smul_smul]
  congr 1
  ring

/-- The field of `A0` is axisymmetric. -/
theorem isEquivariantUnderAxisRotation_farFieldA0 : IsEquivariantUnderAxisRotation farFieldA0 :=
  fun θ x ↦ PDE.FDeriv.Spherical.azimuthalField_axialRotation (fun r ↦ 1 / 10 * r⁻¹)
    (fun _ ↦ 1) θ x

/-- **The field of `A0` is even in `z`**, "the prescribed symmetry" of p. 57. -/
theorem isEvenInZ_farFieldA0 : IsEvenInZ farFieldA0 :=
  isEvenInZ_iff.mpr fun x ↦ PDE.FDeriv.Spherical.azimuthalField_equatorialReflection
    (H := fun r ↦ 1 / 10 * r⁻¹) (A := fun _ ↦ 1) (fun _ ↦ rfl) x

/-- **The field of `A0` is divergence free** away from the origin, the axis included: the
constraint (1.8) for the initial datum. -/
theorem divergence_farFieldA0 {x : ℝ^3} (hx : x ≠ 0) : PDE.divergence farFieldA0 x = 0 :=
  PDE.FDeriv.Spherical.divergence_azimuthalField_eq_zero (H := fun r ↦ 1 / 10 * r⁻¹)
    (A := fun _ ↦ 1) hx ((hasDerivAt_inv (norm_ne_zero_iff.mpr hx)).const_mul (1 / 10))
    (hasDerivAt_const _ _)

/-! ### The remark on simple eigenvalues (p. 50) -/

/-- **A classical eigenfunction of the linearized operator.** The second system of (1.12) of
arXiv:2509.25116v3 in classical form: `v` is `C²` and divergence free, and there is a
differentiable pressure `q` with `-L(U) v + ∇q = λ v` at every point. Here `-L(U) v` is
`NavierStokes.stationaryVelocityLinearization U v` of PDEAtlas. -/
def IsClassicalEigenfunction (U : ℝ^3 → ℝ^3) (lam : ℝ) (v : ℝ^3 → ℝ^3) : Prop :=
  ContDiff ℝ 2 v ∧ (∀ x, PDE.divergence v x = 0) ∧
    ∃ q : ℝ^3 → ℝ, Differentiable ℝ q ∧
      ∀ x, NavierStokes.stationaryVelocityLinearization U v x + gradient q x = lam • v x

/-- The reflected field: `(σ · v)(x) = σ (v (σ x))` for the reflection `σ` in the plane
`z = 0`. This is the action `NavierStokes.Symmetry.act 0 true` of PDEAtlas. -/
theorem act_zero_true_apply (w : ℝ^3 → ℝ^3) (x : ℝ^3) :
    NavierStokes.Symmetry.act 0 true w x =
      equatorialReflection (w (equatorialReflection x)) := by
  rw [NavierStokes.Symmetry.act_true_apply, NavierStokes.Symmetry.act_zero_false]

/-- The gradient of a reflected scalar is the reflected gradient:
`∇(q ∘ σ)(x) = σ (∇q (σ x))`. -/
theorem gradient_comp_equatorialReflection {q : ℝ^3 → ℝ} {x : ℝ^3}
    (hq : DifferentiableAt ℝ q (equatorialReflection x)) :
    gradient (fun y ↦ q (equatorialReflection y)) x =
      equatorialReflection (gradient q (equatorialReflection x)) := by
  have hcomp : HasFDerivAt (fun y : ℝ^3 ↦ q (equatorialReflection y))
      ((fderiv ℝ q (equatorialReflection x)).comp
        (equatorialReflection.toContinuousLinearEquiv : ℝ^3 →L[ℝ] ℝ^3)) x :=
    hq.hasFDerivAt.comp x equatorialReflection.toContinuousLinearEquiv.hasFDerivAt
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_gradient_left, hcomp.fderiv, ContinuousLinearMap.comp_apply, ← inner_gradient_left]
  have h := LinearIsometryEquiv.inner_map_map equatorialReflection
    (gradient q (equatorialReflection x)) (equatorialReflection w)
  rw [equatorialReflection_equatorialReflection] at h
  exact h.symm

/-- **The reflection of an eigenfunction is an eigenfunction**, when the profile is `C²` and
even in `z`. The linearized operator commutes with the reflection
(`NavierStokes.Symmetry.stationaryVelocityLinearization_act`), and the pressure of the reflected
field is `q ∘ σ`. -/
theorem IsClassicalEigenfunction.reflect {U v : ℝ^3 → ℝ^3} {lam : ℝ} (hU : ContDiff ℝ 2 U)
    (hUe : IsEvenInZ U) (h : IsClassicalEigenfunction U lam v) :
    IsClassicalEigenfunction U lam (NavierStokes.Symmetry.act 0 true v) := by
  obtain ⟨hv, hdiv, q, hq, heq⟩ := h
  have hUact : NavierStokes.Symmetry.act 0 true U = U := by
    funext x
    rw [act_zero_true_apply, isEvenInZ_iff.mp hUe, equatorialReflection_equatorialReflection]
  refine ⟨NavierStokes.Symmetry.contDiff_act hv, fun x ↦ ?_,
    fun y ↦ q (equatorialReflection y), hq.comp equatorialReflection.differentiable,
    fun x ↦ ?_⟩
  · rw [NavierStokes.Symmetry.divergence_act ((hv.differentiable (by norm_num)) _)]
    exact hdiv _
  · have h1 := congrFun
      (NavierStokes.Symmetry.stationaryVelocityLinearization_act hU hv 0 true) x
    rw [hUact, act_zero_true_apply] at h1
    rw [h1, gradient_comp_equatorialReflection (hq _), act_zero_true_apply, ← map_add, heq,
      map_smul]

/-- The reflection of fields `v ↦ σ v(σ ·)` as a linear map. -/
def reflectField : (ℝ^3 → ℝ^3) →ₗ[ℝ] (ℝ^3 → ℝ^3) where
  toFun := NavierStokes.Symmetry.act 0 true
  map_add' := NavierStokes.Symmetry.act_add 0 true
  map_smul' := fun c u ↦ by
    rw [RingHom.id_apply]
    exact NavierStokes.Symmetry.act_smul 0 true c u

/-- **Section 5.2, p. 50: a simple eigenvalue at an even profile has an even or an odd
eigenfunction.** "We note that if `λ̃` is a simple eigenvalue, since `Ũ` is even in `z`, `ṽ` must
be either even or odd."

Let `U` be `C²` and even in `z`, and let the classical eigenfunctions for `λ` be the multiples
of one of them, `v₀`. Then every eigenfunction for `λ` is even in `z`, or every one is odd.
"Simple" is read as: the eigenspace is a line. The reflection maps eigenfunctions to
eigenfunctions (`IsClassicalEigenfunction.reflect`) and is an involution, so it acts by `+1` or
by `-1` on the line (`PDE.Analysis.forall_apply_eq_or_forall_apply_eq_neg`). -/
theorem isEvenInZ_or_isOddInZ_of_simple {U v₀ : ℝ^3 → ℝ^3} {lam : ℝ} (hU : ContDiff ℝ 2 U)
    (hUe : IsEvenInZ U) (hv₀ : IsClassicalEigenfunction U lam v₀)
    (hsimple : ∀ v, IsClassicalEigenfunction U lam v → ∃ c : ℝ, v = c • v₀) :
    (∀ v, IsClassicalEigenfunction U lam v → IsEvenInZ v) ∨
      (∀ v, IsClassicalEigenfunction U lam v → IsOddInZ v) := by
  have hRR : reflectField (reflectField v₀) = v₀ := by
    funext x
    change NavierStokes.Symmetry.act 0 true (NavierStokes.Symmetry.act 0 true v₀) x = v₀ x
    rw [act_zero_true_apply, act_zero_true_apply, equatorialReflection_equatorialReflection,
      equatorialReflection_equatorialReflection]
  rcases PDE.Analysis.forall_apply_eq_or_forall_apply_eq_neg (R := reflectField)
    (P := IsClassicalEigenfunction U lam) hsimple (hv₀.reflect hU hUe) hRR with h | h
  · refine Or.inl fun v hv ↦ isEvenInZ_iff.mpr fun x ↦ ?_
    have hx := congrFun (h v hv) (equatorialReflection x)
    change NavierStokes.Symmetry.act 0 true v (equatorialReflection x) =
      v (equatorialReflection x) at hx
    rw [act_zero_true_apply, equatorialReflection_equatorialReflection] at hx
    exact hx.symm
  · refine Or.inr fun v hv ↦ isOddInZ_iff.mpr fun x ↦ ?_
    have hx := congrFun (h v hv) (equatorialReflection x)
    change NavierStokes.Symmetry.act 0 true v (equatorialReflection x) =
      -v (equatorialReflection x) at hx
    rw [act_zero_true_apply, equatorialReflection_equatorialReflection] at hx
    rw [hx, neg_neg]

end NavierStokes.Nonuniqueness.Exact.Construction
