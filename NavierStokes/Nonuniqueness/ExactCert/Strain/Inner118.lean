/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries058
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries059
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner106

/-!
# The rows 472 to 475 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `472` to `475` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0472` to `model0475` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner118_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `472` to `475`.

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

/-- The tests of the row `472` of cells pass on the stored numbers of the rows `471`,
`472`, `473`, `474`. -/
theorem model0472 :
    modelTest 472 0 1410 entries0471 entries0472 entries0473 entries0474 = true := by
  cega

/-- The tests of the row `473` of cells pass on the stored numbers of the rows `472`,
`473`, `474`, `475`. -/
theorem model0473 :
    modelTest 473 0 1410 entries0472 entries0473 entries0474 entries0475 = true := by
  cega

/-- The tests of the row `474` of cells pass on the stored numbers of the rows `473`,
`474`, `475`, `476`. -/
theorem model0474 :
    modelTest 474 0 1410 entries0473 entries0474 entries0475 entries0476 = true := by
  cega

/-- The tests of the row `475` of cells pass on the stored numbers of the rows `474`,
`475`, `476`, `477`. -/
theorem model0475 :
    modelTest 475 0 1410 entries0474 entries0475 entries0476 entries0477 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `472 ≤ j ≤ 475`. -/
theorem inner118_spec (j : ℕ) (ha : 472 ≤ j) (hb : j ≤ 475) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0471_eq entries0472_eq entries0473_eq entries0474_eq
      model0472
  · exact modelTest_of (by decide) entries0472_eq entries0473_eq entries0474_eq entries0475_eq
      model0473
  · exact modelTest_of (by decide) entries0473_eq entries0474_eq entries0475_eq entries0476_eq
      model0474
  · exact modelTest_of (by decide) entries0474_eq entries0475_eq entries0476_eq entries0477_eq
      model0475

end NavierStokes.Nonuniqueness.Exact.November.Strain
