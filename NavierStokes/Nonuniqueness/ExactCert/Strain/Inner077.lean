/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries038
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries039
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner065

/-!
# The rows 308 to 311 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `308` to `311` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0308` to `model0311` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner077_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `308` to `311`.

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

/-- The tests of the row `308` of cells pass on the stored numbers of the rows `307`,
`308`, `309`, `310`. -/
theorem model0308 :
    modelTest 308 0 1410 entries0307 entries0308 entries0309 entries0310 = true := by
  cega

/-- The tests of the row `309` of cells pass on the stored numbers of the rows `308`,
`309`, `310`, `311`. -/
theorem model0309 :
    modelTest 309 0 1410 entries0308 entries0309 entries0310 entries0311 = true := by
  cega

/-- The tests of the row `310` of cells pass on the stored numbers of the rows `309`,
`310`, `311`, `312`. -/
theorem model0310 :
    modelTest 310 0 1410 entries0309 entries0310 entries0311 entries0312 = true := by
  cega

/-- The tests of the row `311` of cells pass on the stored numbers of the rows `310`,
`311`, `312`, `313`. -/
theorem model0311 :
    modelTest 311 0 1410 entries0310 entries0311 entries0312 entries0313 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `308 ≤ j ≤ 311`. -/
theorem inner077_spec (j : ℕ) (ha : 308 ≤ j) (hb : j ≤ 311) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0307_eq entries0308_eq entries0309_eq entries0310_eq
      model0308
  · exact modelTest_of (by decide) entries0308_eq entries0309_eq entries0310_eq entries0311_eq
      model0309
  · exact modelTest_of (by decide) entries0309_eq entries0310_eq entries0311_eq entries0312_eq
      model0310
  · exact modelTest_of (by decide) entries0310_eq entries0311_eq entries0312_eq entries0313_eq
      model0311

end NavierStokes.Nonuniqueness.Exact.November.Strain
