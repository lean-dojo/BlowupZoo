/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries103
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries104
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner196

/-!
# The rows 832 to 835 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `832` to `835` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0832` to `model0835` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner208_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `832` to `835`.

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

/-- The tests of the row `832` of cells pass on the stored numbers of the rows `831`,
`832`, `833`, `834`. -/
theorem model0832 :
    modelTest 832 0 1410 entries0831 entries0832 entries0833 entries0834 = true := by
  cega

/-- The tests of the row `833` of cells pass on the stored numbers of the rows `832`,
`833`, `834`, `835`. -/
theorem model0833 :
    modelTest 833 0 1410 entries0832 entries0833 entries0834 entries0835 = true := by
  cega

/-- The tests of the row `834` of cells pass on the stored numbers of the rows `833`,
`834`, `835`, `836`. -/
theorem model0834 :
    modelTest 834 0 1410 entries0833 entries0834 entries0835 entries0836 = true := by
  cega

/-- The tests of the row `835` of cells pass on the stored numbers of the rows `834`,
`835`, `836`, `837`. -/
theorem model0835 :
    modelTest 835 0 1410 entries0834 entries0835 entries0836 entries0837 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `832 ≤ j ≤ 835`. -/
theorem inner208_spec (j : ℕ) (ha : 832 ≤ j) (hb : j ≤ 835) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0831_eq entries0832_eq entries0833_eq entries0834_eq
      model0832
  · exact modelTest_of (by decide) entries0832_eq entries0833_eq entries0834_eq entries0835_eq
      model0833
  · exact modelTest_of (by decide) entries0833_eq entries0834_eq entries0835_eq entries0836_eq
      model0834
  · exact modelTest_of (by decide) entries0834_eq entries0835_eq entries0836_eq entries0837_eq
      model0835

end NavierStokes.Nonuniqueness.Exact.November.Strain
