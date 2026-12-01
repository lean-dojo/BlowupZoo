/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries018
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries019
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner025

/-!
# The rows 148 to 151 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `148` to `151` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0148` to `model0151` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner037_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `148` to `151`.

## Relations

The test is `modelTest` of `Strain/InnerNodes.lean`, and the stored numbers are those of the
`Entries` modules. `InnerRows.lean` joins the rows.

## What stays open

Nothing beyond the tests.

Written by `Computation/Exact/generate-strain-inner.py`; do not edit.
-/

@[expose] public section

-- The kernel checks the declarations one after the other, so that it releases its work on a row
-- before the next row.
set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November.Strain

/-- The tests of the row `148` of cells pass on the stored numbers of the rows `147`,
`148`, `149`, `150`. -/
theorem model0148 :
    modelTest 148 0 1410 entries0147 entries0148 entries0149 entries0150 = true := by
  cega

/-- The tests of the row `149` of cells pass on the stored numbers of the rows `148`,
`149`, `150`, `151`. -/
theorem model0149 :
    modelTest 149 0 1410 entries0148 entries0149 entries0150 entries0151 = true := by
  cega

/-- The tests of the row `150` of cells pass on the stored numbers of the rows `149`,
`150`, `151`, `152`. -/
theorem model0150 :
    modelTest 150 0 1410 entries0149 entries0150 entries0151 entries0152 = true := by
  cega

/-- The tests of the row `151` of cells pass on the stored numbers of the rows `150`,
`151`, `152`, `153`. -/
theorem model0151 :
    modelTest 151 0 1410 entries0150 entries0151 entries0152 entries0153 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `148 ≤ j ≤ 151`. -/
theorem inner037_spec (j : ℕ) (ha : 148 ≤ j) (hb : j ≤ 151) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0147_eq entries0148_eq entries0149_eq entries0150_eq
      model0148
  · exact modelTest_of (by decide) entries0148_eq entries0149_eq entries0150_eq entries0151_eq
      model0149
  · exact modelTest_of (by decide) entries0149_eq entries0150_eq entries0151_eq entries0152_eq
      model0150
  · exact modelTest_of (by decide) entries0150_eq entries0151_eq entries0152_eq entries0153_eq
      model0151

end NavierStokes.Nonuniqueness.Exact.November.Strain
