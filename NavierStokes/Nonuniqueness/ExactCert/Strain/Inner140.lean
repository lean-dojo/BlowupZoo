/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries069
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries070
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner128

/-!
# The rows 560 to 563 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `560` to `563` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0560` to `model0563` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner140_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `560` to `563`.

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

/-- The tests of the row `560` of cells pass on the stored numbers of the rows `559`,
`560`, `561`, `562`. -/
theorem model0560 :
    modelTest 560 0 1410 entries0559 entries0560 entries0561 entries0562 = true := by
  cega

/-- The tests of the row `561` of cells pass on the stored numbers of the rows `560`,
`561`, `562`, `563`. -/
theorem model0561 :
    modelTest 561 0 1410 entries0560 entries0561 entries0562 entries0563 = true := by
  cega

/-- The tests of the row `562` of cells pass on the stored numbers of the rows `561`,
`562`, `563`, `564`. -/
theorem model0562 :
    modelTest 562 0 1410 entries0561 entries0562 entries0563 entries0564 = true := by
  cega

/-- The tests of the row `563` of cells pass on the stored numbers of the rows `562`,
`563`, `564`, `565`. -/
theorem model0563 :
    modelTest 563 0 1410 entries0562 entries0563 entries0564 entries0565 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `560 ≤ j ≤ 563`. -/
theorem inner140_spec (j : ℕ) (ha : 560 ≤ j) (hb : j ≤ 563) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0559_eq entries0560_eq entries0561_eq entries0562_eq
      model0560
  · exact modelTest_of (by decide) entries0560_eq entries0561_eq entries0562_eq entries0563_eq
      model0561
  · exact modelTest_of (by decide) entries0561_eq entries0562_eq entries0563_eq entries0564_eq
      model0562
  · exact modelTest_of (by decide) entries0562_eq entries0563_eq entries0564_eq entries0565_eq
      model0563

end NavierStokes.Nonuniqueness.Exact.November.Strain
