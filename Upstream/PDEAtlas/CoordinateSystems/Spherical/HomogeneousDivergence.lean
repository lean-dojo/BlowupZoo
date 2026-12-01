/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.CoordinateSystems.Spherical.AxisymmetricField
public import PDE.Analysis.Calculus.Divergence.Locality
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.LinearCombination

/-!
# The divergence of an axisymmetric field that is homogeneous of degree `-1`

## Motivation

A self-similar profile behaves like `A(x/|x|) / |x|` at infinity, with an axisymmetric angular
datum `A`. When is the field `A(x/|x|) / |x|` divergence free, in terms of the components
`(A_r, A_θ, A_φ)(θ)` of the datum?

## The idea

The field has the spherical components `r⁻¹ a(θ)`, where `a(θ)` are the components of the
datum. In the divergence `∂_r u_r + 2 u_r / r + (∂_θ u_θ + cot θ u_θ) / r` the radial terms give
`-a_r/r² + 2 a_r/r² = a_r/r²` and the polar terms give `(a_θ' + cot θ a_θ)/r²`, which is
`(sin θ)⁻¹ (a_θ sin θ)' / r²`. So

`div (A(x/|x|) / |x|) = (a_r + (sin θ)⁻¹ ∂_θ (a_θ sin θ)) / r²`

off the axis, and the field is divergence free there exactly when the bracket vanishes. The
swirl `a_φ` does not enter.

## Main results

Scope of each: all component functions `a : ℝ → Fin 3 → ℝ` that are `C¹` at the polar angle, all
points off the axis (`r > 0`, `0 < θ < π`).

* `homogeneousProfile`, `axisymmetricField_homogeneousProfile`: the components `r⁻¹ a(θ)` and
  the field `x ↦ ‖x‖⁻¹ • (the vector with components a(θ) in the frame at x)`.
* `divergence_axisymmetricField_homogeneousProfile`: the formula above.
* `divergence_eq_of_homogeneous`: the same for any field with these components off the axis.
* `divergence_axisymmetricField_homogeneousProfile_eq_zero_iff`,
  `forall_divergence_homogeneousProfile_eq_zero_iff`: the divergence vanishes at a point, or at
  every point off the axis, exactly when `a_r + (sin θ)⁻¹ ∂_θ (a_θ sin θ) = 0` there.

## Relations

Uses `divergence_axisymmetricField_point`, `eventuallyEq_axisymmetricField` and
`point_notMem_symmetryAxis` (`PDE.CoordinateSystems.Spherical.AxisymmetricField`) and
`Filter.EventuallyEq.divergence_eq`. `PDE.FDeriv.Spherical.divergence_azimuthalField_eq_zero` is
the case of a pure swirl, on the axis too.
`NavierStokes.Nonuniqueness.Exact.Construction.farField_divergenceFree_iff` is the statement for
(5.5) of arXiv:2509.25116v3.

## What stays open

On the axis the formula is not stated: there the components need the conditions of an
axisymmetric smooth field. A datum that is not axisymmetric has a further term
`(sin θ)⁻¹ ∂_φ a_φ`, which is not treated.
-/

@[expose] public noncomputable section

namespace PDE.CoordinateSystems.Spherical

open scoped RealInnerProductSpace Topology
open Set Real

variable {a : ℝ → Fin 3 → ℝ} {r θ : ℝ}

/-- The component functions `(s, t) ↦ s⁻¹ a(t)` of the axisymmetric field that is homogeneous of
degree `-1` with the angular components `a`. -/
def homogeneousProfile (a : ℝ → Fin 3 → ℝ) (s t : ℝ) (k : Fin 3) : ℝ :=
  s⁻¹ * a t k

/-- The components of the homogeneous profile are `s⁻¹` times the angular components. -/
theorem homogeneousProfile_eq_smul (a : ℝ → Fin 3 → ℝ) (s t : ℝ) :
    homogeneousProfile a s t = s⁻¹ • a t :=
  funext fun _ ↦ rfl

/-- The field of the homogeneous profile is `x ↦ ‖x‖⁻¹ A(x/‖x‖)`, where `A` is the vector with
the components `a (polarAngle x)` in the spherical frame at `x`. -/
theorem axisymmetricField_homogeneousProfile (a : ℝ → Fin 3 → ℝ) (x : ℝ^3) :
    axisymmetricField (homogeneousProfile a) x =
      ‖x‖⁻¹ • frameVector (polarAngle x) (azimuthalAngle x) (a (polarAngle x)) := by
  rw [axisymmetricField, homogeneousProfile_eq_smul, map_smul]

/-- The homogeneous profile is as regular in `(r, θ)` as the angular components are in `θ`, at
every radius `r ≠ 0`. -/
theorem contDiffAt_uncurry_homogeneousProfile {n : WithTop ℕ∞} (hr : r ≠ 0)
    (ha : ContDiffAt ℝ n a θ) :
    ContDiffAt ℝ n (Function.uncurry (homogeneousProfile a)) (r, θ) := by
  have h1 : ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ p.1⁻¹) (r, θ) :=
    (contDiffAt_fst (p := (r, θ))).inv hr
  have h2 : ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ a p.2) (r, θ) :=
    ContDiffAt.comp (g := a) (f := Prod.snd) (r, θ) ha contDiffAt_snd
  have h : Function.uncurry (homogeneousProfile a) = fun p : ℝ × ℝ ↦ p.1⁻¹ • a p.2 :=
    funext fun p ↦ homogeneousProfile_eq_smul a p.1 p.2
  rw [h]
  exact h1.smul h2

/-- **The divergence of `A(x/|x|) / |x|` for an axisymmetric datum.** Let the angular components
`a = (a_r, a_θ, a_φ)` be `C¹` at `θ`, with `0 < θ < π`, and let `r > 0`. Then at the spherical
point `(r, θ, φ)`

`div (A(x/|x|) / |x|) = (a_r(θ) + (sin θ)⁻¹ ∂_θ (a_θ sin θ)(θ)) / r²`.

The proof puts the components `r⁻¹ a(θ)` into `divergence_axisymmetricField_point` and applies
the product rule to `a_θ sin θ`. -/
theorem divergence_axisymmetricField_homogeneousProfile (hr : 0 < r) (hθ : θ ∈ Ioo 0 π) (φ : ℝ)
    (ha : ContDiffAt ℝ 1 a θ) :
    PDE.divergence (axisymmetricField (homogeneousProfile a)) (point r θ φ) =
      (a θ 0 + (sin θ)⁻¹ * deriv (fun t ↦ a t 1 * sin t) θ) / r ^ 2 := by
  have hs : sin θ * (sin θ)⁻¹ = 1 := mul_inv_cancel₀ (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have ha1 : DifferentiableAt ℝ (fun t ↦ a t 1) θ :=
    differentiableAt_pi.mp (ha.differentiableAt (by norm_num)) 1
  -- the derivatives of the components in `r` and in `θ`
  have hd0 : deriv (fun s ↦ homogeneousProfile a s θ 0) r = -(r ^ 2)⁻¹ * a θ 0 :=
    ((hasDerivAt_inv hr.ne').mul_const (a θ 0)).deriv
  have hd1 : deriv (fun t ↦ homogeneousProfile a r t 1) θ = r⁻¹ * deriv (fun t ↦ a t 1) θ :=
    deriv_const_mul_field r⁻¹
  have hd2 : deriv (fun t ↦ a t 1 * sin t) θ =
      deriv (fun t ↦ a t 1) θ * sin θ + a θ 1 * cos θ :=
    (ha1.hasDerivAt.fun_mul (Real.hasDerivAt_sin θ)).deriv
  rw [divergence_axisymmetricField_point hr hθ (contDiffAt_uncurry_homogeneousProfile hr.ne' ha),
    hd0, hd1, hd2]
  simp only [homogeneousProfile]
  linear_combination (-(r⁻¹ ^ 2 * deriv (fun t ↦ a t 1) θ)) * hs

/-- **A field with the components `r⁻¹ a(θ)` off the axis.** If `F` has the components
`r⁻¹ a(θ)` in the spherical frame at every point off the axis, then its divergence there is
`(a_r + (sin θ)⁻¹ ∂_θ (a_θ sin θ)) / r²`, for `a` that is `C¹` at `θ`. The field agrees with
`axisymmetricField (homogeneousProfile a)` near the point, and the divergence depends on the
germ only. -/
theorem divergence_eq_of_homogeneous {F : ℝ^3 → ℝ^3}
    (hF : ∀ s t ψ, 0 < s → t ∈ Ioo 0 π → F (point s t ψ) = s⁻¹ • frameVector t ψ (a t))
    (hr : 0 < r) (hθ : θ ∈ Ioo 0 π) (φ : ℝ) (ha : ContDiffAt ℝ 1 a θ) :
    PDE.divergence F (point r θ φ) =
      (a θ 0 + (sin θ)⁻¹ * deriv (fun t ↦ a t 1 * sin t) θ) / r ^ 2 := by
  have hu : ∀ s t ψ, 0 < s → t ∈ Ioo 0 π →
      F (point s t ψ) = frameVector t ψ (homogeneousProfile a s t) := by
    intro s t ψ hs ht
    rw [hF s t ψ hs ht, homogeneousProfile_eq_smul, map_smul]
  have h := (eventuallyEq_axisymmetricField hu (point_notMem_symmetryAxis hr hθ φ)).divergence_eq
  exact h.trans (divergence_axisymmetricField_homogeneousProfile hr hθ φ ha)

/-- **The field `A(x/|x|) / |x|` is divergence free at a point off the axis exactly when
`a_r + (sin θ)⁻¹ ∂_θ (a_θ sin θ) = 0` at its polar angle**, for angular components that are `C¹`
there. -/
theorem divergence_axisymmetricField_homogeneousProfile_eq_zero_iff (hr : 0 < r)
    (hθ : θ ∈ Ioo 0 π) (φ : ℝ) (ha : ContDiffAt ℝ 1 a θ) :
    PDE.divergence (axisymmetricField (homogeneousProfile a)) (point r θ φ) = 0 ↔
      a θ 0 + (sin θ)⁻¹ * deriv (fun t ↦ a t 1 * sin t) θ = 0 := by
  rw [divergence_axisymmetricField_homogeneousProfile hr hθ φ ha, div_eq_zero_iff,
    or_iff_left (pow_ne_zero 2 hr.ne')]

/-- **The field `A(x/|x|) / |x|` is divergence free off the axis exactly when
`a_r + (sin θ)⁻¹ ∂_θ (a_θ sin θ) = 0` on `(0, π)`**, for angular components that are `C¹` on
`(0, π)`. One radius is enough for the direction from the field to the condition. -/
theorem forall_divergence_homogeneousProfile_eq_zero_iff
    (ha : ∀ t ∈ Ioo 0 π, ContDiffAt ℝ 1 a t) :
    (∀ s t ψ, 0 < s → t ∈ Ioo 0 π →
        PDE.divergence (axisymmetricField (homogeneousProfile a)) (point s t ψ) = 0) ↔
      ∀ t ∈ Ioo 0 π, a t 0 + (sin t)⁻¹ * deriv (fun t' ↦ a t' 1 * sin t') t = 0 :=
  ⟨fun h t ht ↦ (divergence_axisymmetricField_homogeneousProfile_eq_zero_iff one_pos ht 0
      (ha t ht)).mp (h 1 t 0 one_pos ht),
    fun h _ t ψ hs ht ↦ (divergence_axisymmetricField_homogeneousProfile_eq_zero_iff hs ht ψ
      (ha t ht)).mpr (h t ht)⟩

end PDE.CoordinateSystems.Spherical
