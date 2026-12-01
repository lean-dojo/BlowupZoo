/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Stationary.Linearization
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Upstream.PDEAtlas.FDeriv.LaplacianSMul
import PDE.FDeriv.Laplacian.Congruence
import Mathlib.Tactic.Module

/-!
# The adjoint expression of the linearized stationary operator

## Motivation

The linearized stationary self-similar operator at a base field `U` is
`L_U v = -(v + x·∇v)/2 + (U·∇)v + (v·∇)U - Δv`. Dual estimates pair `L_U w` with a fixed field
`v` and move the operator to `v`. Which expression in `v` and `U` is the result, and how does it
differ from `L_U v`?

## The idea

Integrating by parts against a test field, with `U` divergence free, the drift `-(x·∇)/2` gives
`(x·∇)/2 + n/2`, the transport `(U·∇)` changes its sign, the Laplacian stays, and the term
`(v·∇)U`, which is the matrix `∇U` applied to `v`, becomes the transposed matrix applied to `v`.
So the expression is

`L_U^* v = ((n - 1)/2) v + (x·∇v)/2 - (U·∇)v + (∇U)ᵀ v - Δv`.

It differs from `L_U v` by terms of first order: `(n/2) v + x·∇v - 2 (U·∇)v - (v·∇)U + (∇U)ᵀ v`.
Like `L_U v` it is linear in `v` at every point, with no regularity hypothesis, and local.
Only the term of order zero depends on the dimension, and in dimension three it is `v`.

## Main results

All for every dimension `n`, every base field `U` and every field `v` (scope: all). The
statement for dimension three is the case `n = 3` of the one before it.

* `stationaryVelocityAdjoint`: the expression `L_U^* v`, as a total term.
* `stationaryVelocityAdjoint_eq_linearization_add`: `L_U^* v` is `L_U v` plus the five terms of
  first order.
* `stationaryVelocityAdjoint_sub_smul`:
  `L_U^* v - ((n - 1)/2) v = (x·∇v)/2 - Δv - (U·∇)v + (∇U)ᵀ v`.
* `stationaryVelocityAdjoint_three_sub`: in dimension three the left side is `L_U^* v - v`.
* `stationaryVelocityAdjoint_const_smul`: `L_U^* (c v) = c L_U^* v`, at every point.
* `stationaryVelocityAdjoint_congr_nhds`: `L_U^* v = L_{U'}^* v'` at a point near which `U = U'`
  and `v = v'`.

## Relations

`stationaryVelocityLinearization` (`PDE/Fluid/NavierStokes/Stationary/Linearization.lean`), next
to which the module belongs. Its additivity and locality are in `LinearizationAdd.lean`, and
its homogeneity is BlowupZoo's `stationaryVelocityLinearization_const_smul`
(`NavierStokes/Nonuniqueness/Profile/FiniteRank/Scaling.lean`), the twin of
`stationaryVelocityAdjoint_const_smul`. The Laplacian of a constant multiple is
`PDE.laplacian_const_smul_field` (`Upstream/PDEAtlas/FDeriv/LaplacianSMul.lean`).

The right side of `stationaryVelocityAdjoint_three_sub` is the field that the staged weak
identity
`NavierStokes.Nonuniqueness.gradientForm_add_convectionForm_add_testedDrift_eq_integral`
(`Upstream/PDEAtlas/Fluid/NavierStokes/Nonuniqueness/WeakLinearizationIdentity.lean`) pairs
with a test field, for every base `B` and every field `V` on `ℝ³` that are smooth away from the
origin. BlowupZoo's `November.weakForm_vbar_eq_inner_h0` (`Exact/Candidates/WeakIdentities.lean`) is
the case of its November fields, where the same expression is the field `h₀` of (4.49) of Hou, Wang
and Yang (arXiv:2509.25116v3, p. 39), `NavierStokes.Nonuniqueness.Exact.November.h0`. So
`h₀ = L_Ū^* v̄ - v̄`, which is `stationaryVelocityAdjoint_three_sub` at `Ū` and `v̄`, and for the
stored field `v` with `v̄ = ρ v` it is `h₀ = ρ (L_Ū^* v - v)` (`November.h0_eq_smul_sub`,
`NavierStokes/Nonuniqueness/Exact/AuxSolve/Reduction.lean`). The tables of `L_Ū^* v - λ v` for
a stored field are in `NavierStokes/Nonuniqueness/Exact/AuxSolve/SolveTables.lean`.

## What stays open

The identity `∫ ⟨L_U w, v⟩ = ∫ ⟨w, L_U^* v⟩` is not proved here. Its weak form, with a test
field in the place of `w`, is the staged identity named in Relations. That module writes the
field out and does not name `stationaryVelocityAdjoint`: neither module imports the other.
-/

@[expose] public noncomputable section

namespace NavierStokes

open scoped Topology

variable {n : ℕ}

/-- **The adjoint expression of the linearized stationary operator** at the base field `U`,
applied to `v`: `((n - 1)/2) v + (x·∇v)/2 - (U·∇)v + (∇U)ᵀ v - Δv`. For a divergence-free `U`
it is what integration by parts makes of `L_U w` paired with `v`. As with `fderiv`, it is a
total term. -/
def stationaryVelocityAdjoint (U v : ℝ^n → ℝ^n) (x : ℝ^n) : ℝ^n :=
  (((n : ℝ) - 1) / 2) • v x + (1 / 2 : ℝ) • fderiv ℝ v x x - PDE.advectiveDerivative U v x +
    ContinuousLinearMap.adjoint (fderiv ℝ U x) (v x) - PDE.laplacian v x

/-- **The adjoint expression is the linearized operator plus terms of first order**: at every
point, `L_U^* v = L_U v + (n/2) v + x·∇v - 2 (U·∇)v - (v·∇)U + (∇U)ᵀ v`. The Laplacians cancel,
so the difference has no second derivative of `v`. -/
theorem stationaryVelocityAdjoint_eq_linearization_add (U v : ℝ^n → ℝ^n) (x : ℝ^n) :
    stationaryVelocityAdjoint U v x =
      stationaryVelocityLinearization U v x + ((n : ℝ) / 2) • v x + fderiv ℝ v x x -
        (2 : ℝ) • PDE.advectiveDerivative U v x - PDE.advectiveDerivative v U x +
        ContinuousLinearMap.adjoint (fderiv ℝ U x) (v x) := by
  simp only [stationaryVelocityAdjoint, stationaryVelocityLinearization]
  module

/-- **The adjoint expression less its term of order zero**, at every point, in every
dimension and with no regularity hypothesis:
`L_U^* v - ((n - 1)/2) v = (x·∇v)/2 - Δv - (U·∇)v + (∇U)ᵀ v`. The right side does not depend on
the dimension. It is the definition with the transport `(U·∇)v` written as the derivative of
`v` in the direction `U`. -/
theorem stationaryVelocityAdjoint_sub_smul (U v : ℝ^n → ℝ^n) (x : ℝ^n) :
    stationaryVelocityAdjoint U v x - (((n : ℝ) - 1) / 2) • v x =
      (1 / 2 : ℝ) • fderiv ℝ v x x - PDE.laplacian v x - fderiv ℝ v x (U x) +
        ContinuousLinearMap.adjoint (fderiv ℝ U x) (v x) := by
  simp only [stationaryVelocityAdjoint, PDE.advectiveDerivative]
  module

/-- **In dimension three the adjoint expression less the field** is
`L_U^* v - v = (x·∇v)/2 - Δv - (U·∇)v + (∇U)ᵀ v`, at every point and with no regularity
hypothesis: the case `n = 3` of `stationaryVelocityAdjoint_sub_smul`, where `(n - 1)/2 = 1`.
The right side is the field that the weak form of the linearization pairs with a test
field. -/
theorem stationaryVelocityAdjoint_three_sub (U v : ℝ^3 → ℝ^3) (x : ℝ^3) :
    stationaryVelocityAdjoint U v x - v x =
      (1 / 2 : ℝ) • fderiv ℝ v x x - PDE.laplacian v x - fderiv ℝ v x (U x) +
        ContinuousLinearMap.adjoint (fderiv ℝ U x) (v x) := by
  have h := stationaryVelocityAdjoint_sub_smul U v x
  have h3 : (((3 : ℕ) : ℝ) - 1) / 2 = 1 := by norm_num
  rwa [h3, one_smul] at h

/-- **The adjoint expression is linear in the field**, at every point and with no regularity
hypothesis: `L_U^* (c v) = c L_U^* v`. The derivative and the Laplacian commute with a constant
factor also where they are zero by convention. -/
theorem stationaryVelocityAdjoint_const_smul (U v : ℝ^n → ℝ^n) (c : ℝ) (x : ℝ^n) :
    stationaryVelocityAdjoint U (c • v) x = c • stationaryVelocityAdjoint U v x := by
  have hD : fderiv ℝ (c • v) = c • fderiv ℝ v := fderiv_const_smul_field c
  simp only [stationaryVelocityAdjoint, PDE.advectiveDerivative, hD,
    PDE.laplacian_const_smul_field, Pi.smul_apply, map_smul, smul_apply]
  module

/-- **The adjoint expression is local.** If `U = U'` and `v = v'` near `x`, then
`L_U^* v = L_{U'}^* v'` at `x`: every term is a value, a derivative or a Laplacian at `x`. -/
theorem stationaryVelocityAdjoint_congr_nhds {U U' v v' : ℝ^n → ℝ^n} {x : ℝ^n}
    (hU : U =ᶠ[𝓝 x] U') (hv : v =ᶠ[𝓝 x] v') :
    stationaryVelocityAdjoint U v x = stationaryVelocityAdjoint U' v' x := by
  simp only [stationaryVelocityAdjoint, PDE.advectiveDerivative, hU.eq_of_nhds, hv.eq_of_nhds,
    hU.fderiv_eq, hv.fderiv_eq, EuclideanLaplacian.laplacian_congr_nhds hv]

end NavierStokes
