/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries043
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries044
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner076

/-!
# The rows 352 to 355 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `352` to `355` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0352` to `model0355` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner088_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `352` to `355`.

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

/-- The tests of the row `352` of cells pass on the stored numbers of the rows `351`,
`352`, `353`, `354`. -/
theorem model0352 :
    modelTest 352 0 1410 entries0351 entries0352 entries0353 entries0354 = true := by
  cega

/-- The tests of the row `353` of cells pass on the stored numbers of the rows `352`,
`353`, `354`, `355`. -/
theorem model0353 :
    modelTest 353 0 1410 entries0352 entries0353 entries0354 entries0355 = true := by
  cega

/-- The tests of the row `354` of cells pass on the stored numbers of the rows `353`,
`354`, `355`, `356`. -/
theorem model0354 :
    modelTest 354 0 1410 entries0353 entries0354 entries0355 entries0356 = true := by
  cega

/-- The tests of the row `355` of cells pass on the stored numbers of the rows `354`,
`355`, `356`, `357`. -/
theorem model0355 :
    modelTest 355 0 1410 entries0354 entries0355 entries0356 entries0357 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `352 ≤ j ≤ 355`. -/
theorem inner088_spec (j : ℕ) (ha : 352 ≤ j) (hb : j ≤ 355) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0351_eq entries0352_eq entries0353_eq entries0354_eq
      model0352
  · exact modelTest_of (by decide) entries0352_eq entries0353_eq entries0354_eq entries0355_eq
      model0353
  · exact modelTest_of (by decide) entries0353_eq entries0354_eq entries0355_eq entries0356_eq
      model0354
  · exact modelTest_of (by decide) entries0354_eq entries0355_eq entries0356_eq entries0357_eq
      model0355

end NavierStokes.Nonuniqueness.Exact.November.Strain
