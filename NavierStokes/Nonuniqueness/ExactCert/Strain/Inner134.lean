/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries066
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries067
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner122

/-!
# The rows 536 to 539 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `536` to `539` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0536` to `model0539` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner134_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `536` to `539`.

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

/-- The tests of the row `536` of cells pass on the stored numbers of the rows `535`,
`536`, `537`, `538`. -/
theorem model0536 :
    modelTest 536 0 1410 entries0535 entries0536 entries0537 entries0538 = true := by
  cega

/-- The tests of the row `537` of cells pass on the stored numbers of the rows `536`,
`537`, `538`, `539`. -/
theorem model0537 :
    modelTest 537 0 1410 entries0536 entries0537 entries0538 entries0539 = true := by
  cega

/-- The tests of the row `538` of cells pass on the stored numbers of the rows `537`,
`538`, `539`, `540`. -/
theorem model0538 :
    modelTest 538 0 1410 entries0537 entries0538 entries0539 entries0540 = true := by
  cega

/-- The tests of the row `539` of cells pass on the stored numbers of the rows `538`,
`539`, `540`, `541`. -/
theorem model0539 :
    modelTest 539 0 1410 entries0538 entries0539 entries0540 entries0541 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `536 ≤ j ≤ 539`. -/
theorem inner134_spec (j : ℕ) (ha : 536 ≤ j) (hb : j ≤ 539) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0535_eq entries0536_eq entries0537_eq entries0538_eq
      model0536
  · exact modelTest_of (by decide) entries0536_eq entries0537_eq entries0538_eq entries0539_eq
      model0537
  · exact modelTest_of (by decide) entries0537_eq entries0538_eq entries0539_eq entries0540_eq
      model0538
  · exact modelTest_of (by decide) entries0538_eq entries0539_eq entries0540_eq entries0541_eq
      model0539

end NavierStokes.Nonuniqueness.Exact.November.Strain
