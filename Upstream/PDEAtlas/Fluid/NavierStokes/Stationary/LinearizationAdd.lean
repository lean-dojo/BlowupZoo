/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Stationary.Linearization
import PDE.FDeriv.Laplacian.Congruence

/-!
# The linearized stationary operator is additive in the field and local

## Motivation

A candidate field is often a sum of parts with different structure, and it is given by a
formula only away from a small set. Can the linearized stationary Navier–Stokes operator be
computed part by part, and from a formula that holds near the point?

## The idea

Yes. Every term of `L_U v` is a value, a first derivative or a Laplacian of `v` at the point,
all linear in `v`, and a derivative at a point depends only on the function near the point.

## Main results

* `stationaryVelocityLinearization_add` (all dimensions, all base fields, all fields that are
  `C²` at the point): `L_U (v + w) = L_U v + L_U w` at the point.
* `stationaryVelocityLinearization_congr_nhds` (all dimensions, all fields): `L_U v = L_{U'} v'`
  at a point near which `U = U'` and `v = v'`.

## Relations

`stationaryVelocityLinearization` is PDEAtlas's (`Fluid/NavierStokes/Stationary/Linearization`),
next to which the module belongs. Level 8 has the homogeneity,
`stationaryVelocityLinearization_const_smul`. The split of a stored odd field into its first
column and the rest (`Exact/Odd/ColumnSplit.lean`) uses both lemmas.

## What stays open

Nothing.
-/

@[expose] public noncomputable section

namespace NavierStokes

open scoped Topology

variable {n : ℕ}

/-- **The linearized operator is additive in the field.** For every base field `U` and fields
`v`, `w` that are `C²` at `x`, `L_U (v + w) = L_U v + L_U w` at `x`. The derivative and the
Laplacian of a sum are the sums, as in `stationaryVelocityOperator_add_smul`. -/
theorem stationaryVelocityLinearization_add (U : ℝ^n → ℝ^n) {v w : ℝ^n → ℝ^n} {x : ℝ^n}
    (hv : ContDiffAt ℝ 2 v x) (hw : ContDiffAt ℝ 2 w x) :
    stationaryVelocityLinearization U (fun y ↦ v y + w y) x =
      stationaryVelocityLinearization U v x + stationaryVelocityLinearization U w x := by
  have hvd : DifferentiableAt ℝ v x := hv.differentiableAt (by norm_num)
  have hwd : DifferentiableAt ℝ w x := hw.differentiableAt (by norm_num)
  have hD : fderiv ℝ (fun y ↦ v y + w y) x = fderiv ℝ v x + fderiv ℝ w x :=
    (hvd.hasFDerivAt.add hwd.hasFDerivAt).fderiv
  have hΔ : PDE.laplacian (fun y ↦ v y + w y) x = PDE.laplacian v x + PDE.laplacian w x := by
    rw [(hv.add hw).coordinate_laplacian_eq_laplacian, hv.coordinate_laplacian_eq_laplacian,
      hw.coordinate_laplacian_eq_laplacian]
    simpa only [Pi.add_def] using hv.laplacian_add hw
  dsimp only [stationaryVelocityLinearization, PDE.advectiveDerivative]
  rw [hΔ]
  simp only [hD, add_apply, map_add]
  module

/-- **The linearized operator is local.** If `U = U'` and `v = v'` near `x`, then
`L_U v = L_{U'} v'` at `x`: every term is a value, a derivative or a Laplacian at `x`. -/
theorem stationaryVelocityLinearization_congr_nhds {U U' v v' : ℝ^n → ℝ^n} {x : ℝ^n}
    (hU : U =ᶠ[𝓝 x] U') (hv : v =ᶠ[𝓝 x] v') :
    stationaryVelocityLinearization U v x = stationaryVelocityLinearization U' v' x := by
  simp only [stationaryVelocityLinearization, PDE.advectiveDerivative, hU.eq_of_nhds,
    hv.eq_of_nhds, hU.fderiv_eq, hv.fderiv_eq, EuclideanLaplacian.laplacian_congr_nhds hv]

end NavierStokes
