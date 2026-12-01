/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries066
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries067
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner121

/-!
# The rows 532 to 535 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `532` to `535` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0532` to `model0535` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner133_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `532` to `535`.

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

/-- The tests of the row `532` of cells pass on the stored numbers of the rows `531`,
`532`, `533`, `534`. -/
theorem model0532 :
    modelTest 532 0 1410 entries0531 entries0532 entries0533 entries0534 = true := by
  cega

/-- The tests of the row `533` of cells pass on the stored numbers of the rows `532`,
`533`, `534`, `535`. -/
theorem model0533 :
    modelTest 533 0 1410 entries0532 entries0533 entries0534 entries0535 = true := by
  cega

/-- The tests of the row `534` of cells pass on the stored numbers of the rows `533`,
`534`, `535`, `536`. -/
theorem model0534 :
    modelTest 534 0 1410 entries0533 entries0534 entries0535 entries0536 = true := by
  cega

/-- The tests of the row `535` of cells pass on the stored numbers of the rows `534`,
`535`, `536`, `537`. -/
theorem model0535 :
    modelTest 535 0 1410 entries0534 entries0535 entries0536 entries0537 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `532 ≤ j ≤ 535`. -/
theorem inner133_spec (j : ℕ) (ha : 532 ≤ j) (hb : j ≤ 535) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0531_eq entries0532_eq entries0533_eq entries0534_eq
      model0532
  · exact modelTest_of (by decide) entries0532_eq entries0533_eq entries0534_eq entries0535_eq
      model0533
  · exact modelTest_of (by decide) entries0533_eq entries0534_eq entries0535_eq entries0536_eq
      model0534
  · exact modelTest_of (by decide) entries0534_eq entries0535_eq entries0536_eq entries0537_eq
      model0535

end NavierStokes.Nonuniqueness.Exact.November.Strain
