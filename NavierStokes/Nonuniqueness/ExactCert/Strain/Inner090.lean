/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries044
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries045
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner078

/-!
# The rows 360 to 363 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `360` to `363` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0360` to `model0363` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner090_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `360` to `363`.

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

/-- The tests of the row `360` of cells pass on the stored numbers of the rows `359`,
`360`, `361`, `362`. -/
theorem model0360 :
    modelTest 360 0 1410 entries0359 entries0360 entries0361 entries0362 = true := by
  cega

/-- The tests of the row `361` of cells pass on the stored numbers of the rows `360`,
`361`, `362`, `363`. -/
theorem model0361 :
    modelTest 361 0 1410 entries0360 entries0361 entries0362 entries0363 = true := by
  cega

/-- The tests of the row `362` of cells pass on the stored numbers of the rows `361`,
`362`, `363`, `364`. -/
theorem model0362 :
    modelTest 362 0 1410 entries0361 entries0362 entries0363 entries0364 = true := by
  cega

/-- The tests of the row `363` of cells pass on the stored numbers of the rows `362`,
`363`, `364`, `365`. -/
theorem model0363 :
    modelTest 363 0 1410 entries0362 entries0363 entries0364 entries0365 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `360 ≤ j ≤ 363`. -/
theorem inner090_spec (j : ℕ) (ha : 360 ≤ j) (hb : j ≤ 363) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0359_eq entries0360_eq entries0361_eq entries0362_eq
      model0360
  · exact modelTest_of (by decide) entries0360_eq entries0361_eq entries0362_eq entries0363_eq
      model0361
  · exact modelTest_of (by decide) entries0361_eq entries0362_eq entries0363_eq entries0364_eq
      model0362
  · exact modelTest_of (by decide) entries0362_eq entries0363_eq entries0364_eq entries0365_eq
      model0363

end NavierStokes.Nonuniqueness.Exact.November.Strain
