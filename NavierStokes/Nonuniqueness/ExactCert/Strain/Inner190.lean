/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries094
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries095
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner178

/-!
# The rows 760 to 763 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `760` to `763` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0760` to `model0763` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner190_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `760` to `763`.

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

/-- The tests of the row `760` of cells pass on the stored numbers of the rows `759`,
`760`, `761`, `762`. -/
theorem model0760 :
    modelTest 760 0 1410 entries0759 entries0760 entries0761 entries0762 = true := by
  cega

/-- The tests of the row `761` of cells pass on the stored numbers of the rows `760`,
`761`, `762`, `763`. -/
theorem model0761 :
    modelTest 761 0 1410 entries0760 entries0761 entries0762 entries0763 = true := by
  cega

/-- The tests of the row `762` of cells pass on the stored numbers of the rows `761`,
`762`, `763`, `764`. -/
theorem model0762 :
    modelTest 762 0 1410 entries0761 entries0762 entries0763 entries0764 = true := by
  cega

/-- The tests of the row `763` of cells pass on the stored numbers of the rows `762`,
`763`, `764`, `765`. -/
theorem model0763 :
    modelTest 763 0 1410 entries0762 entries0763 entries0764 entries0765 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `760 ≤ j ≤ 763`. -/
theorem inner190_spec (j : ℕ) (ha : 760 ≤ j) (hb : j ≤ 763) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0759_eq entries0760_eq entries0761_eq entries0762_eq
      model0760
  · exact modelTest_of (by decide) entries0760_eq entries0761_eq entries0762_eq entries0763_eq
      model0761
  · exact modelTest_of (by decide) entries0761_eq entries0762_eq entries0763_eq entries0764_eq
      model0762
  · exact modelTest_of (by decide) entries0762_eq entries0763_eq entries0764_eq entries0765_eq
      model0763

end NavierStokes.Nonuniqueness.Exact.November.Strain
