/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries057
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries058
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner104

/-!
# The rows 464 to 467 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `464` to `467` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0464` to `model0467` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner116_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `464` to `467`.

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

/-- The tests of the row `464` of cells pass on the stored numbers of the rows `463`,
`464`, `465`, `466`. -/
theorem model0464 :
    modelTest 464 0 1410 entries0463 entries0464 entries0465 entries0466 = true := by
  cega

/-- The tests of the row `465` of cells pass on the stored numbers of the rows `464`,
`465`, `466`, `467`. -/
theorem model0465 :
    modelTest 465 0 1410 entries0464 entries0465 entries0466 entries0467 = true := by
  cega

/-- The tests of the row `466` of cells pass on the stored numbers of the rows `465`,
`466`, `467`, `468`. -/
theorem model0466 :
    modelTest 466 0 1410 entries0465 entries0466 entries0467 entries0468 = true := by
  cega

/-- The tests of the row `467` of cells pass on the stored numbers of the rows `466`,
`467`, `468`, `469`. -/
theorem model0467 :
    modelTest 467 0 1410 entries0466 entries0467 entries0468 entries0469 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `464 ≤ j ≤ 467`. -/
theorem inner116_spec (j : ℕ) (ha : 464 ≤ j) (hb : j ≤ 467) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0463_eq entries0464_eq entries0465_eq entries0466_eq
      model0464
  · exact modelTest_of (by decide) entries0464_eq entries0465_eq entries0466_eq entries0467_eq
      model0465
  · exact modelTest_of (by decide) entries0465_eq entries0466_eq entries0467_eq entries0468_eq
      model0466
  · exact modelTest_of (by decide) entries0466_eq entries0467_eq entries0468_eq entries0469_eq
      model0467

end NavierStokes.Nonuniqueness.Exact.November.Strain
