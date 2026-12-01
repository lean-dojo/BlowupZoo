/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries079
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries080
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner148

/-!
# The rows 640 to 643 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `640` to `643` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0640` to `model0643` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner160_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `640` to `643`.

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

/-- The tests of the row `640` of cells pass on the stored numbers of the rows `639`,
`640`, `641`, `642`. -/
theorem model0640 :
    modelTest 640 0 1410 entries0639 entries0640 entries0641 entries0642 = true := by
  cega

/-- The tests of the row `641` of cells pass on the stored numbers of the rows `640`,
`641`, `642`, `643`. -/
theorem model0641 :
    modelTest 641 0 1410 entries0640 entries0641 entries0642 entries0643 = true := by
  cega

/-- The tests of the row `642` of cells pass on the stored numbers of the rows `641`,
`642`, `643`, `644`. -/
theorem model0642 :
    modelTest 642 0 1410 entries0641 entries0642 entries0643 entries0644 = true := by
  cega

/-- The tests of the row `643` of cells pass on the stored numbers of the rows `642`,
`643`, `644`, `645`. -/
theorem model0643 :
    modelTest 643 0 1410 entries0642 entries0643 entries0644 entries0645 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `640 ≤ j ≤ 643`. -/
theorem inner160_spec (j : ℕ) (ha : 640 ≤ j) (hb : j ≤ 643) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0639_eq entries0640_eq entries0641_eq entries0642_eq
      model0640
  · exact modelTest_of (by decide) entries0640_eq entries0641_eq entries0642_eq entries0643_eq
      model0641
  · exact modelTest_of (by decide) entries0641_eq entries0642_eq entries0643_eq entries0644_eq
      model0642
  · exact modelTest_of (by decide) entries0642_eq entries0643_eq entries0644_eq entries0645_eq
      model0643

end NavierStokes.Nonuniqueness.Exact.November.Strain
