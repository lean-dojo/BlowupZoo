/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries063
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries064
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner115

/-!
# The rows 508 to 511 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `508` to `511` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0508` to `model0511` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner127_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `508` to `511`.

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

/-- The tests of the row `508` of cells pass on the stored numbers of the rows `507`,
`508`, `509`, `510`. -/
theorem model0508 :
    modelTest 508 0 1410 entries0507 entries0508 entries0509 entries0510 = true := by
  cega

/-- The tests of the row `509` of cells pass on the stored numbers of the rows `508`,
`509`, `510`, `511`. -/
theorem model0509 :
    modelTest 509 0 1410 entries0508 entries0509 entries0510 entries0511 = true := by
  cega

/-- The tests of the row `510` of cells pass on the stored numbers of the rows `509`,
`510`, `511`, `512`. -/
theorem model0510 :
    modelTest 510 0 1410 entries0509 entries0510 entries0511 entries0512 = true := by
  cega

/-- The tests of the row `511` of cells pass on the stored numbers of the rows `510`,
`511`, `512`, `513`. -/
theorem model0511 :
    modelTest 511 0 1410 entries0510 entries0511 entries0512 entries0513 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `508 ≤ j ≤ 511`. -/
theorem inner127_spec (j : ℕ) (ha : 508 ≤ j) (hb : j ≤ 511) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0507_eq entries0508_eq entries0509_eq entries0510_eq
      model0508
  · exact modelTest_of (by decide) entries0508_eq entries0509_eq entries0510_eq entries0511_eq
      model0509
  · exact modelTest_of (by decide) entries0509_eq entries0510_eq entries0511_eq entries0512_eq
      model0510
  · exact modelTest_of (by decide) entries0510_eq entries0511_eq entries0512_eq entries0513_eq
      model0511

end NavierStokes.Nonuniqueness.Exact.November.Strain
