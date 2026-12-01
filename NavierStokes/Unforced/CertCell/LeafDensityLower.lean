/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.RowProfileDefs
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis

/-!
# The mode density at a point of a cell is bounded below by the leaf values

For each cell and each resolved label, the density of the coercive estimate at a point is replaced
by leaf values: two constants, a matrix and a penalty.
`Breakdown.CertCell.CellCalculus.leafDensityLower_holds` shows that this does not increase the
density at any point of the rectangle, for a valid cell box and valid leaf values (`IsLeafValues`).
This is `LeafDensityLowerStatement`: the two constants times `x₂²` and `x_c²`, plus the matrix form
and the penalty at `(s, v)`, are at most `(coef ι p).value` at `x₂`, `x_c` and norms of `s`, `v`.
`NavierStokes.Unforced.CertCell.AssemblyPotentialLeaf` uses it.

## Motivation

On each cell and for each resolved label, the cell layer replaces the pointwise density of
the coercive estimate, whose coefficients depend on the point, by leaf values: two
constants, a matrix on the twelve components of the gradient mode and the velocity mode,
and a penalty. The replacement must not increase the density. The module proves the
pointwise inequality, the proposition `LeafDensityLowerStatement`. It serves the potential
stage of the assembly of the cell layer (question `unforced`).

## The idea

The density `ModeCoefficients.value` is the coefficient `hess` times `x₂²`, plus `curlHess`
times `x_c²`, plus the value of the three other coefficients on the squares of the norms of
`s` and `v`. The validity of the leaf values (`IsLeafValues`) says that the two floors are
at most `hess` and `curlHess` on the rectangle, and that the matrix form plus the penalty is
at most the value of the three other coefficients (`matrix_le`). Since `x₂²` and `x_c²` are
nonnegative, the three inequalities add up.

## Main results

* **all** `Breakdown.CertCell.CellCalculus.leafDensityLower_holds`: the proposition
  `LeafDensityLowerStatement`. For a valid cell box, valid leaf values `T`
  (`IsLeafValues K resolved coef ch T`), a resolved label `ι`, a point `p` of the rectangle,
  real `x₂`, `x_c`, an array `s` and a vector `v`:
  the sum of `T.hessFloor ι x₂²`, `T.curlHessFloor ι x_c²`,
  `sesqValue (T.localMatrix ι p) (pairVec s v)` and `T.boxPenalty ι s v` is at most
  `(coef ι p).value x₂ x_c √(sumSq s) √(curlSq s) √(vecSq v)`.

The 3 other declarations are private: `sumSq`, `curlSq` and `vecSq` are nonnegative.

## Relations

The statement is defined in `NavierStokes.Unforced.CertCell.CellCalculusStatements`; the
structures `LeafValues`, `IsLeafValues` and `ModeCoefficients` in
`NavierStokes.Unforced.CertCell.StatementDefs`. The theorem is used in
`NavierStokes.Unforced.CertCell.AssemblyPotentialLeaf`.

## What stays open

That the leaf values of a cell system are valid is a condition of the cell system: it
contains the three inequalities at every point of the rectangle.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CertCell

namespace CellCalculus

open SteadyCert CellCert CellCert.CellAnalysis CellCert.CellFormula CellCert.Assembly CellCert.CellEnergy LocalField

/-- The proposition `LeafDensityLowerStatement`. For a valid cell box, valid leaf values `T`
(`IsLeafValues K resolved coef ch T`), a resolved label `ι`, a point `p` of the rectangle, real
`x2`, `xc`, an array `s` and a vector `v`: the sum of `T.hessFloor ι * x2 ^ 2`,
`T.curlHessFloor ι * xc ^ 2`, `sesqValue (T.localMatrix ι p) (pairVec s v)` and `T.boxPenalty ι s v`
is at most `(coef ι p).value x2 xc √(sumSq s) √(curlSq s) √(vecSq v)`. -/
theorem leafDensityLower_holds : LeafDensityLowerStatement := by
  intro K _ resolved coef ch T hT ι hι p hp x2 xc s v
  have hm := hT.matrix_le ι hι p hp s v
  have hh := hT.hessFloor_le ι hι p hp
  have hc := hT.curlHessFloor_le ι hι p hp
  have h1 : Real.sqrt (sumSq s) ^ 2 = sumSq s := Real.sq_sqrt (CellCert.CellAnalysis.sumSq_nonneg s)
  have h2 : Real.sqrt (curlSq s) ^ 2 = curlSq s := Real.sq_sqrt (CellCert.CellAnalysis.curlSq_nonneg s)
  have h3 : Real.sqrt (vecSq v) ^ 2 = vecSq v := Real.sq_sqrt (CellCert.CellAnalysis.vecSq_nonneg v)
  have hx2 : T.hessFloor ι * x2 ^ 2 ≤ (coef ι p).hess * x2 ^ 2 :=
    mul_le_mul_of_nonneg_right hh (sq_nonneg x2)
  have hxc : T.curlHessFloor ι * xc ^ 2 ≤ (coef ι p).curlHess * xc ^ 2 :=
    mul_le_mul_of_nonneg_right hc (sq_nonneg xc)
  unfold ModeCoefficients.value
  rw [h1, h2, h3]
  unfold coefPairValue at hm
  linarith

end CellCalculus

end CertCell

end Breakdown
