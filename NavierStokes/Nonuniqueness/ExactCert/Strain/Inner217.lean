/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries108
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner205

/-!
# The rows 868 to 868 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `868` to `868` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0868` to `model0868` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner217_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `868` to `868`.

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

/-- The tests of the row `868` of cells pass on the stored numbers of the rows `867`,
`868`, `869`, `870`. -/
theorem model0868 :
    modelTest 868 0 1410 entries0867 entries0868 entries0869 entries0870 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `868 ≤ j ≤ 868`. -/
theorem inner217_spec (j : ℕ) (ha : 868 ≤ j) (hb : j ≤ 868) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0867_eq entries0868_eq entries0869_eq entries0870_eq
      model0868

end NavierStokes.Nonuniqueness.Exact.November.Strain
