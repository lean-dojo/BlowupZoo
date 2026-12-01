/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries056
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries057
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner102

/-!
# The rows 456 to 459 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `456` to `459` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0456` to `model0459` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner114_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `456` to `459`.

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

/-- The tests of the row `456` of cells pass on the stored numbers of the rows `455`,
`456`, `457`, `458`. -/
theorem model0456 :
    modelTest 456 0 1410 entries0455 entries0456 entries0457 entries0458 = true := by
  cega

/-- The tests of the row `457` of cells pass on the stored numbers of the rows `456`,
`457`, `458`, `459`. -/
theorem model0457 :
    modelTest 457 0 1410 entries0456 entries0457 entries0458 entries0459 = true := by
  cega

/-- The tests of the row `458` of cells pass on the stored numbers of the rows `457`,
`458`, `459`, `460`. -/
theorem model0458 :
    modelTest 458 0 1410 entries0457 entries0458 entries0459 entries0460 = true := by
  cega

/-- The tests of the row `459` of cells pass on the stored numbers of the rows `458`,
`459`, `460`, `461`. -/
theorem model0459 :
    modelTest 459 0 1410 entries0458 entries0459 entries0460 entries0461 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `456 ≤ j ≤ 459`. -/
theorem inner114_spec (j : ℕ) (ha : 456 ≤ j) (hb : j ≤ 459) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0455_eq entries0456_eq entries0457_eq entries0458_eq
      model0456
  · exact modelTest_of (by decide) entries0456_eq entries0457_eq entries0458_eq entries0459_eq
      model0457
  · exact modelTest_of (by decide) entries0457_eq entries0458_eq entries0459_eq entries0460_eq
      model0458
  · exact modelTest_of (by decide) entries0458_eq entries0459_eq entries0460_eq entries0461_eq
      model0459

end NavierStokes.Nonuniqueness.Exact.November.Strain
