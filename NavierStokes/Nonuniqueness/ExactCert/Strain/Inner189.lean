/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries094
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries095
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner177

/-!
# The rows 756 to 759 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `756` to `759` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0756` to `model0759` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner189_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `756` to `759`.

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

/-- The tests of the row `756` of cells pass on the stored numbers of the rows `755`,
`756`, `757`, `758`. -/
theorem model0756 :
    modelTest 756 0 1410 entries0755 entries0756 entries0757 entries0758 = true := by
  cega

/-- The tests of the row `757` of cells pass on the stored numbers of the rows `756`,
`757`, `758`, `759`. -/
theorem model0757 :
    modelTest 757 0 1410 entries0756 entries0757 entries0758 entries0759 = true := by
  cega

/-- The tests of the row `758` of cells pass on the stored numbers of the rows `757`,
`758`, `759`, `760`. -/
theorem model0758 :
    modelTest 758 0 1410 entries0757 entries0758 entries0759 entries0760 = true := by
  cega

/-- The tests of the row `759` of cells pass on the stored numbers of the rows `758`,
`759`, `760`, `761`. -/
theorem model0759 :
    modelTest 759 0 1410 entries0758 entries0759 entries0760 entries0761 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `756 ≤ j ≤ 759`. -/
theorem inner189_spec (j : ℕ) (ha : 756 ≤ j) (hb : j ≤ 759) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0755_eq entries0756_eq entries0757_eq entries0758_eq
      model0756
  · exact modelTest_of (by decide) entries0756_eq entries0757_eq entries0758_eq entries0759_eq
      model0757
  · exact modelTest_of (by decide) entries0757_eq entries0758_eq entries0759_eq entries0760_eq
      model0758
  · exact modelTest_of (by decide) entries0758_eq entries0759_eq entries0760_eq entries0761_eq
      model0759

end NavierStokes.Nonuniqueness.Exact.November.Strain
