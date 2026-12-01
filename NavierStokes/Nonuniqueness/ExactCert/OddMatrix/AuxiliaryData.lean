/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Data.Rat.Defs

/-!
# The centres of the source coefficients of the auxiliary bound

## Motivation

Step 7 of the authors' computation replaces the coefficients `c_j` of the field `g₀` of (4.49) by
fixed centres. Which centres?

## The idea

Float values of `μ_j - ⟨Q ψ̄_j, v̄⟩`, with `μ_j` the stored multiplier of the odd inverse field `j`,
rounded to the grid `2^-30`. The authors take the binary midpoints of their interval enclosures of
the same numbers. The bound (4.87) holds for any centres; their choice only decides how small the
residual `Z` and the radii are.

## Main results

* `centerC` (one example, the November data): the 25 centres.

## Relations

`Enclosures.lean` states (4.87) with these centres, through
`November.eigenvalue_functional_le_of_coeff`. The values come from the planner
`Computation/Exact/plan-grids.py` (mode `odd`); Lean trusts none of them.

## What stays open

Nothing is proved in this module. Written by `Computation/Exact/generate-odd-matrix-tests.py`; do
not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddMatrix

/-- The centres `c⁰_j` of the source coefficients of Step 7, in units of `2^-30`: float values of
`μ_j - ⟨Q ψ̄_j, v̄⟩`. -/
def centerCList : List ℤ :=
  [-21891159508, 19794796422, 5623380023, -4947477379, -5023809643, 3195991847, -2399514242,
  1208241239, -2435965696, 1203598772, -1586419208, 623158720, 635638773, -640910096,
  -936452679, -9053724, 820098898, -114663023, -380797428, 511202713, -80304225, -554403763,
  -143401223, -326200910, -7425206]

/-- The centre `c⁰_j` of the source coefficient `j`, a rational number on the grid `2^-30`. -/
def centerC (j : Fin 25) : ℚ := (centerCList.getD j.val 0 : ℤ) / 2 ^ 30

end NavierStokes.Nonuniqueness.Exact.OddMatrix
