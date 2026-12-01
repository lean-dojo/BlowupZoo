/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries042
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries043
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner073

/-!
# The rows 340 to 343 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `340` to `343` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0340` to `model0343` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner085_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `340` to `343`.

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

/-- The tests of the row `340` of cells pass on the stored numbers of the rows `339`,
`340`, `341`, `342`. -/
theorem model0340 :
    modelTest 340 0 1410 entries0339 entries0340 entries0341 entries0342 = true := by
  cega

/-- The tests of the row `341` of cells pass on the stored numbers of the rows `340`,
`341`, `342`, `343`. -/
theorem model0341 :
    modelTest 341 0 1410 entries0340 entries0341 entries0342 entries0343 = true := by
  cega

/-- The tests of the row `342` of cells pass on the stored numbers of the rows `341`,
`342`, `343`, `344`. -/
theorem model0342 :
    modelTest 342 0 1410 entries0341 entries0342 entries0343 entries0344 = true := by
  cega

/-- The tests of the row `343` of cells pass on the stored numbers of the rows `342`,
`343`, `344`, `345`. -/
theorem model0343 :
    modelTest 343 0 1410 entries0342 entries0343 entries0344 entries0345 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `340 ≤ j ≤ 343`. -/
theorem inner085_spec (j : ℕ) (ha : 340 ≤ j) (hb : j ≤ 343) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0339_eq entries0340_eq entries0341_eq entries0342_eq
      model0340
  · exact modelTest_of (by decide) entries0340_eq entries0341_eq entries0342_eq entries0343_eq
      model0341
  · exact modelTest_of (by decide) entries0341_eq entries0342_eq entries0343_eq entries0344_eq
      model0342
  · exact modelTest_of (by decide) entries0342_eq entries0343_eq entries0344_eq entries0345_eq
      model0343

end NavierStokes.Nonuniqueness.Exact.November.Strain
