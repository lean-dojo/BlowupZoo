/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries077
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries078
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner143

/-!
# The rows 620 to 623 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `620` to `623` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0620` to `model0623` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner155_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `620` to `623`.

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

/-- The tests of the row `620` of cells pass on the stored numbers of the rows `619`,
`620`, `621`, `622`. -/
theorem model0620 :
    modelTest 620 0 1410 entries0619 entries0620 entries0621 entries0622 = true := by
  cega

/-- The tests of the row `621` of cells pass on the stored numbers of the rows `620`,
`621`, `622`, `623`. -/
theorem model0621 :
    modelTest 621 0 1410 entries0620 entries0621 entries0622 entries0623 = true := by
  cega

/-- The tests of the row `622` of cells pass on the stored numbers of the rows `621`,
`622`, `623`, `624`. -/
theorem model0622 :
    modelTest 622 0 1410 entries0621 entries0622 entries0623 entries0624 = true := by
  cega

/-- The tests of the row `623` of cells pass on the stored numbers of the rows `622`,
`623`, `624`, `625`. -/
theorem model0623 :
    modelTest 623 0 1410 entries0622 entries0623 entries0624 entries0625 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `620 ≤ j ≤ 623`. -/
theorem inner155_spec (j : ℕ) (ha : 620 ≤ j) (hb : j ≤ 623) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0619_eq entries0620_eq entries0621_eq entries0622_eq
      model0620
  · exact modelTest_of (by decide) entries0620_eq entries0621_eq entries0622_eq entries0623_eq
      model0621
  · exact modelTest_of (by decide) entries0621_eq entries0622_eq entries0623_eq entries0624_eq
      model0622
  · exact modelTest_of (by decide) entries0622_eq entries0623_eq entries0624_eq entries0625_eq
      model0623

end NavierStokes.Nonuniqueness.Exact.November.Strain
