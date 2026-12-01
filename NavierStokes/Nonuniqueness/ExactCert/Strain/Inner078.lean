/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries038
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries039
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner066

/-!
# The rows 312 to 315 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `312` to `315` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0312` to `model0315` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner078_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `312` to `315`.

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

/-- The tests of the row `312` of cells pass on the stored numbers of the rows `311`,
`312`, `313`, `314`. -/
theorem model0312 :
    modelTest 312 0 1410 entries0311 entries0312 entries0313 entries0314 = true := by
  cega

/-- The tests of the row `313` of cells pass on the stored numbers of the rows `312`,
`313`, `314`, `315`. -/
theorem model0313 :
    modelTest 313 0 1410 entries0312 entries0313 entries0314 entries0315 = true := by
  cega

/-- The tests of the row `314` of cells pass on the stored numbers of the rows `313`,
`314`, `315`, `316`. -/
theorem model0314 :
    modelTest 314 0 1410 entries0313 entries0314 entries0315 entries0316 = true := by
  cega

/-- The tests of the row `315` of cells pass on the stored numbers of the rows `314`,
`315`, `316`, `317`. -/
theorem model0315 :
    modelTest 315 0 1410 entries0314 entries0315 entries0316 entries0317 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `312 ≤ j ≤ 315`. -/
theorem inner078_spec (j : ℕ) (ha : 312 ≤ j) (hb : j ≤ 315) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0311_eq entries0312_eq entries0313_eq entries0314_eq
      model0312
  · exact modelTest_of (by decide) entries0312_eq entries0313_eq entries0314_eq entries0315_eq
      model0313
  · exact modelTest_of (by decide) entries0313_eq entries0314_eq entries0315_eq entries0316_eq
      model0314
  · exact modelTest_of (by decide) entries0314_eq entries0315_eq entries0316_eq entries0317_eq
      model0315

end NavierStokes.Nonuniqueness.Exact.November.Strain
