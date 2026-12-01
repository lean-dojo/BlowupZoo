/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries006
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries007
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner002

/-!
# The rows 56 to 59 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `56` to `59` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0056` to `model0059` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner014_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `56` to `59`.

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

/-- The tests of the row `56` of cells pass on the stored numbers of the rows `55`,
`56`, `57`, `58`. -/
theorem model0056 :
    modelTest 56 0 1410 entries0055 entries0056 entries0057 entries0058 = true := by
  cega

/-- The tests of the row `57` of cells pass on the stored numbers of the rows `56`,
`57`, `58`, `59`. -/
theorem model0057 :
    modelTest 57 0 1410 entries0056 entries0057 entries0058 entries0059 = true := by
  cega

/-- The tests of the row `58` of cells pass on the stored numbers of the rows `57`,
`58`, `59`, `60`. -/
theorem model0058 :
    modelTest 58 0 1410 entries0057 entries0058 entries0059 entries0060 = true := by
  cega

/-- The tests of the row `59` of cells pass on the stored numbers of the rows `58`,
`59`, `60`, `61`. -/
theorem model0059 :
    modelTest 59 0 1410 entries0058 entries0059 entries0060 entries0061 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `56 ≤ j ≤ 59`. -/
theorem inner014_spec (j : ℕ) (ha : 56 ≤ j) (hb : j ≤ 59) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0055_eq entries0056_eq entries0057_eq entries0058_eq
      model0056
  · exact modelTest_of (by decide) entries0056_eq entries0057_eq entries0058_eq entries0059_eq
      model0057
  · exact modelTest_of (by decide) entries0057_eq entries0058_eq entries0059_eq entries0060_eq
      model0058
  · exact modelTest_of (by decide) entries0058_eq entries0059_eq entries0060_eq entries0061_eq
      model0059

end NavierStokes.Nonuniqueness.Exact.November.Strain
