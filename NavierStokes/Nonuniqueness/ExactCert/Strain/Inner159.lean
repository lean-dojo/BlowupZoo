/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries079
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries080
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner147

/-!
# The rows 636 to 639 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `636` to `639` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0636` to `model0639` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner159_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `636` to `639`.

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

/-- The tests of the row `636` of cells pass on the stored numbers of the rows `635`,
`636`, `637`, `638`. -/
theorem model0636 :
    modelTest 636 0 1410 entries0635 entries0636 entries0637 entries0638 = true := by
  cega

/-- The tests of the row `637` of cells pass on the stored numbers of the rows `636`,
`637`, `638`, `639`. -/
theorem model0637 :
    modelTest 637 0 1410 entries0636 entries0637 entries0638 entries0639 = true := by
  cega

/-- The tests of the row `638` of cells pass on the stored numbers of the rows `637`,
`638`, `639`, `640`. -/
theorem model0638 :
    modelTest 638 0 1410 entries0637 entries0638 entries0639 entries0640 = true := by
  cega

/-- The tests of the row `639` of cells pass on the stored numbers of the rows `638`,
`639`, `640`, `641`. -/
theorem model0639 :
    modelTest 639 0 1410 entries0638 entries0639 entries0640 entries0641 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `636 ≤ j ≤ 639`. -/
theorem inner159_spec (j : ℕ) (ha : 636 ≤ j) (hb : j ≤ 639) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0635_eq entries0636_eq entries0637_eq entries0638_eq
      model0636
  · exact modelTest_of (by decide) entries0636_eq entries0637_eq entries0638_eq entries0639_eq
      model0637
  · exact modelTest_of (by decide) entries0637_eq entries0638_eq entries0639_eq entries0640_eq
      model0638
  · exact modelTest_of (by decide) entries0638_eq entries0639_eq entries0640_eq entries0641_eq
      model0639

end NavierStokes.Nonuniqueness.Exact.November.Strain
