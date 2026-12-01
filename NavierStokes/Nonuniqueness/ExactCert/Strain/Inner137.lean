/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries068
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries069
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner125

/-!
# The rows 548 to 551 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `548` to `551` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0548` to `model0551` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner137_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `548` to `551`.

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

/-- The tests of the row `548` of cells pass on the stored numbers of the rows `547`,
`548`, `549`, `550`. -/
theorem model0548 :
    modelTest 548 0 1410 entries0547 entries0548 entries0549 entries0550 = true := by
  cega

/-- The tests of the row `549` of cells pass on the stored numbers of the rows `548`,
`549`, `550`, `551`. -/
theorem model0549 :
    modelTest 549 0 1410 entries0548 entries0549 entries0550 entries0551 = true := by
  cega

/-- The tests of the row `550` of cells pass on the stored numbers of the rows `549`,
`550`, `551`, `552`. -/
theorem model0550 :
    modelTest 550 0 1410 entries0549 entries0550 entries0551 entries0552 = true := by
  cega

/-- The tests of the row `551` of cells pass on the stored numbers of the rows `550`,
`551`, `552`, `553`. -/
theorem model0551 :
    modelTest 551 0 1410 entries0550 entries0551 entries0552 entries0553 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `548 ≤ j ≤ 551`. -/
theorem inner137_spec (j : ℕ) (ha : 548 ≤ j) (hb : j ≤ 551) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0547_eq entries0548_eq entries0549_eq entries0550_eq
      model0548
  · exact modelTest_of (by decide) entries0548_eq entries0549_eq entries0550_eq entries0551_eq
      model0549
  · exact modelTest_of (by decide) entries0549_eq entries0550_eq entries0551_eq entries0552_eq
      model0550
  · exact modelTest_of (by decide) entries0550_eq entries0551_eq entries0552_eq entries0553_eq
      model0551

end NavierStokes.Nonuniqueness.Exact.November.Strain
