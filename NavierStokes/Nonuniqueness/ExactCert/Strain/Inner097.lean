/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries048
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries049
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner085

/-!
# The rows 388 to 391 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `388` to `391` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0388` to `model0391` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner097_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `388` to `391`.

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

/-- The tests of the row `388` of cells pass on the stored numbers of the rows `387`,
`388`, `389`, `390`. -/
theorem model0388 :
    modelTest 388 0 1410 entries0387 entries0388 entries0389 entries0390 = true := by
  cega

/-- The tests of the row `389` of cells pass on the stored numbers of the rows `388`,
`389`, `390`, `391`. -/
theorem model0389 :
    modelTest 389 0 1410 entries0388 entries0389 entries0390 entries0391 = true := by
  cega

/-- The tests of the row `390` of cells pass on the stored numbers of the rows `389`,
`390`, `391`, `392`. -/
theorem model0390 :
    modelTest 390 0 1410 entries0389 entries0390 entries0391 entries0392 = true := by
  cega

/-- The tests of the row `391` of cells pass on the stored numbers of the rows `390`,
`391`, `392`, `393`. -/
theorem model0391 :
    modelTest 391 0 1410 entries0390 entries0391 entries0392 entries0393 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `388 ≤ j ≤ 391`. -/
theorem inner097_spec (j : ℕ) (ha : 388 ≤ j) (hb : j ≤ 391) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0387_eq entries0388_eq entries0389_eq entries0390_eq
      model0388
  · exact modelTest_of (by decide) entries0388_eq entries0389_eq entries0390_eq entries0391_eq
      model0389
  · exact modelTest_of (by decide) entries0389_eq entries0390_eq entries0391_eq entries0392_eq
      model0390
  · exact modelTest_of (by decide) entries0390_eq entries0391_eq entries0392_eq entries0393_eq
      model0391

end NavierStokes.Nonuniqueness.Exact.November.Strain
