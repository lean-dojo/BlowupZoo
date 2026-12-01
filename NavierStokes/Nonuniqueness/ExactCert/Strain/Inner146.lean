/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries072
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries073
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner134

/-!
# The rows 584 to 587 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `584` to `587` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0584` to `model0587` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner146_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `584` to `587`.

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

/-- The tests of the row `584` of cells pass on the stored numbers of the rows `583`,
`584`, `585`, `586`. -/
theorem model0584 :
    modelTest 584 0 1410 entries0583 entries0584 entries0585 entries0586 = true := by
  cega

/-- The tests of the row `585` of cells pass on the stored numbers of the rows `584`,
`585`, `586`, `587`. -/
theorem model0585 :
    modelTest 585 0 1410 entries0584 entries0585 entries0586 entries0587 = true := by
  cega

/-- The tests of the row `586` of cells pass on the stored numbers of the rows `585`,
`586`, `587`, `588`. -/
theorem model0586 :
    modelTest 586 0 1410 entries0585 entries0586 entries0587 entries0588 = true := by
  cega

/-- The tests of the row `587` of cells pass on the stored numbers of the rows `586`,
`587`, `588`, `589`. -/
theorem model0587 :
    modelTest 587 0 1410 entries0586 entries0587 entries0588 entries0589 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `584 ≤ j ≤ 587`. -/
theorem inner146_spec (j : ℕ) (ha : 584 ≤ j) (hb : j ≤ 587) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0583_eq entries0584_eq entries0585_eq entries0586_eq
      model0584
  · exact modelTest_of (by decide) entries0584_eq entries0585_eq entries0586_eq entries0587_eq
      model0585
  · exact modelTest_of (by decide) entries0585_eq entries0586_eq entries0587_eq entries0588_eq
      model0586
  · exact modelTest_of (by decide) entries0586_eq entries0587_eq entries0588_eq entries0589_eq
      model0587

end NavierStokes.Nonuniqueness.Exact.November.Strain
