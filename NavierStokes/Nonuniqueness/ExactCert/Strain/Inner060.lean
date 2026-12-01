/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries029
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries030
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner048

/-!
# The rows 240 to 243 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `240` to `243` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0240` to `model0243` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner060_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `240` to `243`.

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

/-- The tests of the row `240` of cells pass on the stored numbers of the rows `239`,
`240`, `241`, `242`. -/
theorem model0240 :
    modelTest 240 0 1410 entries0239 entries0240 entries0241 entries0242 = true := by
  cega

/-- The tests of the row `241` of cells pass on the stored numbers of the rows `240`,
`241`, `242`, `243`. -/
theorem model0241 :
    modelTest 241 0 1410 entries0240 entries0241 entries0242 entries0243 = true := by
  cega

/-- The tests of the row `242` of cells pass on the stored numbers of the rows `241`,
`242`, `243`, `244`. -/
theorem model0242 :
    modelTest 242 0 1410 entries0241 entries0242 entries0243 entries0244 = true := by
  cega

/-- The tests of the row `243` of cells pass on the stored numbers of the rows `242`,
`243`, `244`, `245`. -/
theorem model0243 :
    modelTest 243 0 1410 entries0242 entries0243 entries0244 entries0245 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `240 ≤ j ≤ 243`. -/
theorem inner060_spec (j : ℕ) (ha : 240 ≤ j) (hb : j ≤ 243) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0239_eq entries0240_eq entries0241_eq entries0242_eq
      model0240
  · exact modelTest_of (by decide) entries0240_eq entries0241_eq entries0242_eq entries0243_eq
      model0241
  · exact modelTest_of (by decide) entries0241_eq entries0242_eq entries0243_eq entries0244_eq
      model0242
  · exact modelTest_of (by decide) entries0242_eq entries0243_eq entries0244_eq entries0245_eq
      model0243

end NavierStokes.Nonuniqueness.Exact.November.Strain
