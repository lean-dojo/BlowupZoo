/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.CoordinateSystems.Spherical.Calculus
public import PDE.CoordinateSystems.Spherical.Matrix

/-!
# The pairing of an operator in the coordinates of the spherical frame

## Motivation

A pointwise inequality `⟪A v, v⟫ ≥ c |v|²` for an operator `A` on `ℝ³` is checked in the
spherical frame of a point, where the fields of an axisymmetric problem have simple
components. What is `⟪A v, v⟫` in the frame coordinates of `v`?

## The idea

The frame `e₀, e₁, e₂` at the angles `(θ, φ)` is orthonormal, so `v = ∑ₖ ⟪eₖ, v⟫ eₖ` and the
pairing is the quadratic form of the frame matrix `⟪eᵢ, A eⱼ⟫` at the coordinates `⟪eₖ, v⟫`.
For the operator `matrixInFrame θ φ S` the frame matrix is `S`.

## Main results

* `inner_apply_self_eq_sum_frame` (all continuous linear maps of `ℝ³`, all angles):
  `⟪A v, v⟫ = ∑ᵢⱼ ⟪eᵢ, v⟫ ⟪eⱼ, v⟫ ⟪eᵢ, A eⱼ⟫`.
* `inner_frame_matrixInFrame_frame` (all matrices, all angles):
  `⟪eᵢ, (matrixInFrame θ φ S) eⱼ⟫ = S i j`.

## Relations

`frameVector_inner_frame`, `matrixInFrame_eq_sum_rankOne`, `orthonormal_frame` (PDEAtlas).
BlowupZoo's level 8 has both statements as private lemmas of
`NavierStokes/Nonuniqueness/Profile/FluidCompensationFrame.lean`; level 8 is not edited, so the
copies stay until PDEAtlas has the lemmas. The reduction of (4.71) of Hou, Wang and Yang to the
meridian quarter plane (`Exact/Compensation/Fluid.lean`) uses them.

## What stays open

Nothing here.
-/

@[expose] public section

namespace PDE.CoordinateSystems.Spherical

open scoped RealInnerProductSpace

/-- The pairing `⟪A v, v⟫` in the frame coordinates `⟪eₖ, v⟫` of `v`: the quadratic form of the
frame matrix `⟪eᵢ, A eⱼ⟫`. -/
theorem inner_apply_self_eq_sum_frame (θ φ : ℝ) (A : ℝ^3 →L[ℝ] ℝ^3) (v : ℝ^3) :
    ⟪A v, v⟫ = ∑ i, ∑ j, ⟪frame θ φ i, v⟫ * ⟪frame θ φ j, v⟫ *
      ⟪frame θ φ i, A (frame θ φ j)⟫ := by
  conv_lhs => rw [← frameVector_inner_frame θ φ v]
  simp only [frameVector, Fintype.linearCombination_apply, map_sum, map_smul, sum_inner,
    inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm (frame θ φ i)]
  ring

/-- The frame matrix of the Cartesian operator of a component matrix is that matrix. -/
theorem inner_frame_matrixInFrame_frame (θ φ : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (i j : Fin 3) : ⟪frame θ φ i, matrixInFrame θ φ A (frame θ φ j)⟫ = A i j := by
  simp [matrixInFrame_eq_sum_rankOne, inner_sum, real_inner_smul_right,
    orthonormal_iff_ite.mp (orthonormal_frame θ φ)]

end PDE.CoordinateSystems.Spherical
