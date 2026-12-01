/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries051
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries052
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner091

/-!
# The rows 412 to 415 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `412` to `415` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0412` to `model0415` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner103_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `412` to `415`.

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

/-- The tests of the row `412` of cells pass on the stored numbers of the rows `411`,
`412`, `413`, `414`. -/
theorem model0412 :
    modelTest 412 0 1410 entries0411 entries0412 entries0413 entries0414 = true := by
  cega

/-- The tests of the row `413` of cells pass on the stored numbers of the rows `412`,
`413`, `414`, `415`. -/
theorem model0413 :
    modelTest 413 0 1410 entries0412 entries0413 entries0414 entries0415 = true := by
  cega

/-- The tests of the row `414` of cells pass on the stored numbers of the rows `413`,
`414`, `415`, `416`. -/
theorem model0414 :
    modelTest 414 0 1410 entries0413 entries0414 entries0415 entries0416 = true := by
  cega

/-- The tests of the row `415` of cells pass on the stored numbers of the rows `414`,
`415`, `416`, `417`. -/
theorem model0415 :
    modelTest 415 0 1410 entries0414 entries0415 entries0416 entries0417 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `412 ≤ j ≤ 415`. -/
theorem inner103_spec (j : ℕ) (ha : 412 ≤ j) (hb : j ≤ 415) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0411_eq entries0412_eq entries0413_eq entries0414_eq
      model0412
  · exact modelTest_of (by decide) entries0412_eq entries0413_eq entries0414_eq entries0415_eq
      model0413
  · exact modelTest_of (by decide) entries0413_eq entries0414_eq entries0415_eq entries0416_eq
      model0414
  · exact modelTest_of (by decide) entries0414_eq entries0415_eq entries0416_eq entries0417_eq
      model0415

end NavierStokes.Nonuniqueness.Exact.November.Strain
