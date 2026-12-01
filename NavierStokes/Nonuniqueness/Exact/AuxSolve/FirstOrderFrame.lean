/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.AuxSolve.TransposedConvection
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.TrigFrame

/-!
# The terms of first order of fields that agree with fields of tables near a point

## Motivation

Level 8 has the weighted frame components of the drift `-(u + x·∇u)/2` and of the transport
`(a·∇)u` as values of tables, and `TransposedConvection.lean` those of the transposed term
`(∇a)ᵀ u`, when `a` and `u` are the fields `field s A`, `field s U` of tables in `(β, θ)`. The
fields of the proof are not of this form: a profile, a finite-rank field or a stored field is a
Cartesian field that agrees with the field of its tables near every point off the symmetry
axis. Level 8 goes from one to the other inside each proof, three times in
`Profile/FiniteRank/Odd/TrigFrame.lean` alone. Which statements make the passage once?

## The idea

The three terms read the fields through their values and their derivatives at the point, and
two fields that agree near a point have the same value and the same derivative there. So each
identity holds for every field that agrees near the point with a field of tables. Of a field
that enters through its value only, equality at the point is enough.

## Main results

All at the point of radius `s tan β`, `β ∈ (0, π/2)`, and polar angle `θ ∈ (0, π)`, for every
scale `s > 0`, all tables and all output degrees that hold the products (scope: all).

* `inner_frame_drift_of_eventuallyEq` (fields `u` that agree with `field s U` near the point):
  the frame components of `-(u + x·∇u)/2`, times `sin β / cos² β`, are the values of `drift U`.
* `inner_frame_advectiveDerivative_of_eventuallyEq` (fields `u` that agree with `field s U` near
  the point, fields `a` with the value of `field s A` at the point, swirl tables without cosines
  in `θ`): those of `(a·∇)u` are the values of `convection s A U`.
* `inner_frame_adjoint_fderiv_of_eventuallyEq` (fields `a` that agree with `field s A` near the
  point, fields `u` with the value of `field s U` at the point, swirl tables without cosines in
  `θ`): those of `(∇a)ᵀ u` are the values of `transposedConvection s A U`.
* Three examples: level 8's `OddCoefficients.inner_frame_drift`,
  `OddCoefficients.inner_frame_stationaryTransport` and
  `OddCoefficients.inner_frame_transportStationary`, for an odd finite-rank field and a profile
  of one scale, are cases of the first two statements.

## Relations

Uses `inner_frame_drift`, `inner_frame_convection` (`Profile/CompactifiedTrigFrame.lean`), next
to which the first two statements belong, `inner_frame_adjoint_fderiv`
(`TransposedConvection.lean`), and Mathlib's `Filter.EventuallyEq.eq_of_nhds`,
`Filter.EventuallyEq.fderiv_eq`. `Exact/AuxSolve/SolveTables.lean` applies the three statements
to a stored odd field and a profile. Level 8 writes the same passage out in
`DecayingCoefficients.inner_frame_interaction` (`Profile/FiniteRank/Interaction.lean`) and in
`inner_frame_fieldOperator` (`Profile/FiniteRank/OperatorTrig.lean`); these are not linked here.

## What stays open

The vector Laplacian and the pressure gradient have no statement of this kind here
(`inner_frame_laplacian`, `inner_frame_pressureGradient` of level 8 are for fields of tables).
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.CompactifiedTrig

open PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems PDE.CoordinateSystems.Spherical Set
open scoped RealInnerProductSpace Topology

variable {Mβ Mθ Kβ Kθ Nβ Nθ : ℕ} {s β θ : ℝ} {a u : ℝ^3 → ℝ^3}
  {A : Fin 3 → TrigPoly2 Kβ Kθ ℝ} {U : Fin 3 → TrigPoly2 Mβ Mθ ℝ}

/-- **The weighted drift of a field that agrees with a field of tables near the point.** If
`u` agrees with `field s U` near the point of radius `s tan β` and polar angle `θ`, then the
frame component `k` of `-(u + x·∇u)/2` at the point, times `sin β / cos² β`, is the value of
`drift U k`. The value and the derivative of `u` at the point are those of `field s U`, for
which the identity is `inner_frame_drift`. -/
theorem inner_frame_drift_of_eventuallyEq (hs : 0 < s) (hβ : β ∈ Ioo 0 (Real.pi / 2))
    (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) (hu : u =ᶠ[𝓝 (point (s * Real.tan β) θ φ)] field s U)
    (h₁ : Mβ + 2 ≤ Nβ) (h₂ : Mθ ≤ Nθ) (k : Fin 3) :
    Real.sin β / Real.cos β ^ 2 * ⟪frame θ φ k, (-(1 / 2) : ℝ) •
      (u (point (s * Real.tan β) θ φ) +
        fderiv ℝ u (point (s * Real.tan β) θ φ) (point (s * Real.tan β) θ φ))⟫ =
      (drift U k : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  rw [hu.eq_of_nhds, hu.fderiv_eq]
  exact inner_frame_drift hs hβ hθ φ U h₁ h₂ k

/-- **The weighted transport `(a·∇)u` of fields that agree with fields of tables at the
point.** If `u` agrees with `field s U` near the point of radius `s tan β` and polar angle `θ`,
and `a` has the value of `field s A` at the point, then the frame component `k` of `(a·∇)u` at
the point, times `sin β / cos² β`, is the value of `convection s A U k`. The transport reads `u`
through its derivative and `a` through its value, and for the fields of the tables the identity
is `inner_frame_convection`. -/
theorem inner_frame_advectiveDerivative_of_eventuallyEq (hs : 0 < s)
    (hβ : β ∈ Ioo 0 (Real.pi / 2)) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ)
    (ha : a (point (s * Real.tan β) θ φ) = field s A (point (s * Real.tan β) θ φ))
    (hu : u =ᶠ[𝓝 (point (s * Real.tan β) θ φ)] field s U)
    (hA : ∀ i k l, (A 2).coeff i 0 k l = 0) (hU : ∀ i k l, (U 2).coeff i 0 k l = 0)
    (h₁ : Kβ + Mβ + 3 ≤ Nβ) (h₂ : Kθ + Mθ + 1 ≤ Nθ) (k : Fin 3) :
    Real.sin β / Real.cos β ^ 2 * ⟪frame θ φ k,
      PDE.advectiveDerivative a u (point (s * Real.tan β) θ φ)⟫ =
      (convection s A U k : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  unfold PDE.advectiveDerivative
  rw [hu.fderiv_eq, ha]
  exact inner_frame_convection hs hβ hθ φ hA hU h₁ h₂ k

/-- **The weighted transposed term `(∇a)ᵀ u` of fields that agree with fields of tables at the
point.** If `a` agrees with `field s A` near the point of radius `s tan β` and polar angle `θ`,
and `u` has the value of `field s U` at the point, then the frame component `k` of the adjoint
of the derivative of `a` applied to `u`, times `sin β / cos² β`, is the value of
`transposedConvection s A U k`. The term reads `a` through its derivative and `u` through its
value, and for the fields of the tables the identity is `inner_frame_adjoint_fderiv`. -/
theorem inner_frame_adjoint_fderiv_of_eventuallyEq (hs : 0 < s)
    (hβ : β ∈ Ioo 0 (Real.pi / 2)) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ)
    (ha : a =ᶠ[𝓝 (point (s * Real.tan β) θ φ)] field s A)
    (hu : u (point (s * Real.tan β) θ φ) = field s U (point (s * Real.tan β) θ φ))
    (hA : ∀ i k l, (A 2).coeff i 0 k l = 0) (hU : ∀ i k l, (U 2).coeff i 0 k l = 0)
    (h₁ : Kβ + Mβ + 3 ≤ Nβ) (h₂ : Kθ + Mθ + 1 ≤ Nθ) (k : Fin 3) :
    Real.sin β / Real.cos β ^ 2 * ⟪frame θ φ k,
      ContinuousLinearMap.adjoint (fderiv ℝ a (point (s * Real.tan β) θ φ))
        (u (point (s * Real.tan β) θ φ))⟫ =
      (transposedConvection s A U k : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  rw [ha.fderiv_eq, hu]
  exact inner_frame_adjoint_fderiv hs hβ hθ φ hA hU h₁ h₂ k

/-! ### Level 8's statements for an odd finite-rank field as cases -/

/-- Level 8's drift of an odd finite-rank field is `inner_frame_drift_of_eventuallyEq` at the
field, which agrees with the field of its tables off the axis. -/
example : type_of% @NavierStokes.Nonuniqueness.FiniteRank.OddCoefficients.inner_frame_drift := by
  intro M L Nβ Nθ B β θ hs hβ hθ φ h₁ h₂ k
  exact inner_frame_drift_of_eventuallyEq hs hβ hθ φ
    (B.cartesianVelocity_eventuallyEq (point_notMem_symmetryAxis (mul_tan_pos hs hβ) hθ φ))
    h₁ h₂ k

/-- Level 8's transport of an odd finite-rank field by a profile of its scale is
`inner_frame_advectiveDerivative_of_eventuallyEq` with the profile as the transporting field. -/
example : type_of%
    @NavierStokes.Nonuniqueness.FiniteRank.OddCoefficients.inner_frame_stationaryTransport := by
  intro M L N K Nβ Nθ B A β θ hs hA hβ hθ φ h₁ h₂ k
  have hx := point_notMem_symmetryAxis (mul_tan_pos hs hβ) hθ φ
  have ha := A.cartesianVelocity_eventuallyEq hx
  rw [hA] at ha
  exact inner_frame_advectiveDerivative_of_eventuallyEq (a := A.cartesianVelocity) hs hβ hθ φ
    ha.eq_of_nhds (B.cartesianVelocity_eventuallyEq hx)
    A.velocityTrig_supported.swirl_coeff_cos_θ B.swirlTrig_coeff_cos_θ h₁ h₂ k

/-- Level 8's transport of a profile by an odd finite-rank field of its scale is
`inner_frame_advectiveDerivative_of_eventuallyEq` with the field as the transporting field. -/
example : type_of%
    @NavierStokes.Nonuniqueness.FiniteRank.OddCoefficients.inner_frame_transportStationary := by
  intro M L N K Nβ Nθ B A β θ hs hA hβ hθ φ h₁ h₂ k
  have hx := point_notMem_symmetryAxis (mul_tan_pos hs hβ) hθ φ
  have ha := A.cartesianVelocity_eventuallyEq hx
  rw [hA] at ha
  exact inner_frame_advectiveDerivative_of_eventuallyEq (a := B.cartesianVelocity) hs hβ hθ φ
    (B.cartesianVelocity_eventuallyEq hx).eq_of_nhds ha B.swirlTrig_coeff_cos_θ
    A.velocityTrig_supported.swirl_coeff_cos_θ h₁ h₂ k

end NavierStokes.SpectralProfile.CompactifiedTrig
