/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.FDeriv.Operators
import PDE.FDeriv.Calculus

/-!
# The coordinate Laplacian of a constant multiple of a map

## Motivation

A normalized field is a constant multiple of a stored one, and the constant is often known
only through bounds. Does the coordinate Laplacian `PDE.laplacian` commute with a constant
factor for maps into a vector space, at points where nothing is known about the map?

## The idea

Yes. Mathlib's total derivative commutes with multiplication by a constant also where it is
zero by convention, so each coordinate derivative does, and the Laplacian is a sum of iterated
coordinate derivatives.

## Main results

* `PDE.laplacian_const_smul_field` (scope: all dimensions, all maps into a real normed space,
  all constants, all points): `Δ (c • f) = c • Δ f`.
* An `example`: PDEAtlas's `PDE.laplacian_const_smul`, the statement for real functions, is
  the case of real values.

## Relations

`PDE.partialDeriv_const_smul` (`PDE/FDeriv/PartialDeriv.lean`). PDEAtlas has the case of real
functions, `PDE.laplacian_const_smul` (`PDE/FDeriv/Calculus.lean`), next to which this lemma
belongs; the name follows Mathlib's `fderiv_const_smul_field`. The proof is the step `hL` of
BlowupZoo's `NavierStokes.stationaryVelocityLinearization_const_smul`
(`NavierStokes/Nonuniqueness/Profile/FiniteRank/Scaling.lean`), which keeps its own text: that
folder imports no staged module. BlowupZoo uses the lemma for the adjoint expression of the
linearized stationary operator
(`Upstream/PDEAtlas/Fluid/NavierStokes/Stationary/LinearizationAdjoint.lean`) and for the
normalized eigenfunction of Hou, Wang and Yang
(`NavierStokes/Nonuniqueness/Exact/AuxSolve/Reduction.lean`).

## What stays open

Nothing.
-/

@[expose] public section

namespace PDE

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The coordinate Laplacian commutes with a constant factor**, for maps into any real
normed space, at every point and with no regularity hypothesis: `Δ (c • f) = c • Δ f`. -/
theorem laplacian_const_smul_field (c : ℝ) (f : ℝ^n → E) (x : ℝ^n) :
    laplacian (c • f) x = c • laplacian f x := by
  simp only [laplacian, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun y ↦ (∂[i] (c • f)) y) = fun y ↦ c • (∂[i] f) y from
    funext fun y ↦ partialDeriv_const_smul (f := f) c]
  exact partialDeriv_const_smul c

/-- PDEAtlas's `PDE.laplacian_const_smul` (`PDE/FDeriv/Calculus.lean`), the statement for real
functions with the multiple written as `fun y ↦ c * f y`, is the case `E = ℝ` of
`laplacian_const_smul_field`: for real values `c • f` is that function and `c • Δ f x` is
`c * Δ f x`, by definition. -/
example : type_of% @PDE.laplacian_const_smul := fun c f x ↦ laplacian_const_smul_field c f x

end PDE
