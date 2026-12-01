/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries011
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries012
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner011

/-!
# The rows 92 to 95 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `92` to `95` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0092` to `model0095` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner023_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `92` to `95`.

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

/-- The tests of the row `92` of cells pass on the stored numbers of the rows `91`,
`92`, `93`, `94`. -/
theorem model0092 :
    modelTest 92 0 1410 entries0091 entries0092 entries0093 entries0094 = true := by
  cega

/-- The tests of the row `93` of cells pass on the stored numbers of the rows `92`,
`93`, `94`, `95`. -/
theorem model0093 :
    modelTest 93 0 1410 entries0092 entries0093 entries0094 entries0095 = true := by
  cega

/-- The tests of the row `94` of cells pass on the stored numbers of the rows `93`,
`94`, `95`, `96`. -/
theorem model0094 :
    modelTest 94 0 1410 entries0093 entries0094 entries0095 entries0096 = true := by
  cega

/-- The tests of the row `95` of cells pass on the stored numbers of the rows `94`,
`95`, `96`, `97`. -/
theorem model0095 :
    modelTest 95 0 1410 entries0094 entries0095 entries0096 entries0097 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `92 ≤ j ≤ 95`. -/
theorem inner023_spec (j : ℕ) (ha : 92 ≤ j) (hb : j ≤ 95) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0091_eq entries0092_eq entries0093_eq entries0094_eq
      model0092
  · exact modelTest_of (by decide) entries0092_eq entries0093_eq entries0094_eq entries0095_eq
      model0093
  · exact modelTest_of (by decide) entries0093_eq entries0094_eq entries0095_eq entries0096_eq
      model0094
  · exact modelTest_of (by decide) entries0094_eq entries0095_eq entries0096_eq entries0097_eq
      model0095

end NavierStokes.Nonuniqueness.Exact.November.Strain
