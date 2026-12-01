/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries075
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries076
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner140

/-!
# The rows 608 to 611 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `608` to `611` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0608` to `model0611` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner152_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `608` to `611`.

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

/-- The tests of the row `608` of cells pass on the stored numbers of the rows `607`,
`608`, `609`, `610`. -/
theorem model0608 :
    modelTest 608 0 1410 entries0607 entries0608 entries0609 entries0610 = true := by
  cega

/-- The tests of the row `609` of cells pass on the stored numbers of the rows `608`,
`609`, `610`, `611`. -/
theorem model0609 :
    modelTest 609 0 1410 entries0608 entries0609 entries0610 entries0611 = true := by
  cega

/-- The tests of the row `610` of cells pass on the stored numbers of the rows `609`,
`610`, `611`, `612`. -/
theorem model0610 :
    modelTest 610 0 1410 entries0609 entries0610 entries0611 entries0612 = true := by
  cega

/-- The tests of the row `611` of cells pass on the stored numbers of the rows `610`,
`611`, `612`, `613`. -/
theorem model0611 :
    modelTest 611 0 1410 entries0610 entries0611 entries0612 entries0613 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `608 ≤ j ≤ 611`. -/
theorem inner152_spec (j : ℕ) (ha : 608 ≤ j) (hb : j ≤ 611) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0607_eq entries0608_eq entries0609_eq entries0610_eq
      model0608
  · exact modelTest_of (by decide) entries0608_eq entries0609_eq entries0610_eq entries0611_eq
      model0609
  · exact modelTest_of (by decide) entries0609_eq entries0610_eq entries0611_eq entries0612_eq
      model0610
  · exact modelTest_of (by decide) entries0610_eq entries0611_eq entries0612_eq entries0613_eq
      model0611

end NavierStokes.Nonuniqueness.Exact.November.Strain
