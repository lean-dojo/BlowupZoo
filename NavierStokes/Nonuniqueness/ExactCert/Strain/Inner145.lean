/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries072
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries073
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner133

/-!
# The rows 580 to 583 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `580` to `583` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0580` to `model0583` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner145_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `580` to `583`.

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

/-- The tests of the row `580` of cells pass on the stored numbers of the rows `579`,
`580`, `581`, `582`. -/
theorem model0580 :
    modelTest 580 0 1410 entries0579 entries0580 entries0581 entries0582 = true := by
  cega

/-- The tests of the row `581` of cells pass on the stored numbers of the rows `580`,
`581`, `582`, `583`. -/
theorem model0581 :
    modelTest 581 0 1410 entries0580 entries0581 entries0582 entries0583 = true := by
  cega

/-- The tests of the row `582` of cells pass on the stored numbers of the rows `581`,
`582`, `583`, `584`. -/
theorem model0582 :
    modelTest 582 0 1410 entries0581 entries0582 entries0583 entries0584 = true := by
  cega

/-- The tests of the row `583` of cells pass on the stored numbers of the rows `582`,
`583`, `584`, `585`. -/
theorem model0583 :
    modelTest 583 0 1410 entries0582 entries0583 entries0584 entries0585 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `580 ≤ j ≤ 583`. -/
theorem inner145_spec (j : ℕ) (ha : 580 ≤ j) (hb : j ≤ 583) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0579_eq entries0580_eq entries0581_eq entries0582_eq
      model0580
  · exact modelTest_of (by decide) entries0580_eq entries0581_eq entries0582_eq entries0583_eq
      model0581
  · exact modelTest_of (by decide) entries0581_eq entries0582_eq entries0583_eq entries0584_eq
      model0582
  · exact modelTest_of (by decide) entries0582_eq entries0583_eq entries0584_eq entries0585_eq
      model0583

end NavierStokes.Nonuniqueness.Exact.November.Strain
