/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries045
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries046
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner079

/-!
# The rows 364 to 367 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `364` to `367` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0364` to `model0367` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner091_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `364` to `367`.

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

/-- The tests of the row `364` of cells pass on the stored numbers of the rows `363`,
`364`, `365`, `366`. -/
theorem model0364 :
    modelTest 364 0 1410 entries0363 entries0364 entries0365 entries0366 = true := by
  cega

/-- The tests of the row `365` of cells pass on the stored numbers of the rows `364`,
`365`, `366`, `367`. -/
theorem model0365 :
    modelTest 365 0 1410 entries0364 entries0365 entries0366 entries0367 = true := by
  cega

/-- The tests of the row `366` of cells pass on the stored numbers of the rows `365`,
`366`, `367`, `368`. -/
theorem model0366 :
    modelTest 366 0 1410 entries0365 entries0366 entries0367 entries0368 = true := by
  cega

/-- The tests of the row `367` of cells pass on the stored numbers of the rows `366`,
`367`, `368`, `369`. -/
theorem model0367 :
    modelTest 367 0 1410 entries0366 entries0367 entries0368 entries0369 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `364 ≤ j ≤ 367`. -/
theorem inner091_spec (j : ℕ) (ha : 364 ≤ j) (hb : j ≤ 367) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0363_eq entries0364_eq entries0365_eq entries0366_eq
      model0364
  · exact modelTest_of (by decide) entries0364_eq entries0365_eq entries0366_eq entries0367_eq
      model0365
  · exact modelTest_of (by decide) entries0365_eq entries0366_eq entries0367_eq entries0368_eq
      model0366
  · exact modelTest_of (by decide) entries0366_eq entries0367_eq entries0368_eq entries0369_eq
      model0367

end NavierStokes.Nonuniqueness.Exact.November.Strain
