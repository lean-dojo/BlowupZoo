/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries067
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries068
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner124

/-!
# The rows 544 to 547 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `544` to `547` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0544` to `model0547` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner136_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `544` to `547`.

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

/-- The tests of the row `544` of cells pass on the stored numbers of the rows `543`,
`544`, `545`, `546`. -/
theorem model0544 :
    modelTest 544 0 1410 entries0543 entries0544 entries0545 entries0546 = true := by
  cega

/-- The tests of the row `545` of cells pass on the stored numbers of the rows `544`,
`545`, `546`, `547`. -/
theorem model0545 :
    modelTest 545 0 1410 entries0544 entries0545 entries0546 entries0547 = true := by
  cega

/-- The tests of the row `546` of cells pass on the stored numbers of the rows `545`,
`546`, `547`, `548`. -/
theorem model0546 :
    modelTest 546 0 1410 entries0545 entries0546 entries0547 entries0548 = true := by
  cega

/-- The tests of the row `547` of cells pass on the stored numbers of the rows `546`,
`547`, `548`, `549`. -/
theorem model0547 :
    modelTest 547 0 1410 entries0546 entries0547 entries0548 entries0549 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `544 ≤ j ≤ 547`. -/
theorem inner136_spec (j : ℕ) (ha : 544 ≤ j) (hb : j ≤ 547) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0543_eq entries0544_eq entries0545_eq entries0546_eq
      model0544
  · exact modelTest_of (by decide) entries0544_eq entries0545_eq entries0546_eq entries0547_eq
      model0545
  · exact modelTest_of (by decide) entries0545_eq entries0546_eq entries0547_eq entries0548_eq
      model0546
  · exact modelTest_of (by decide) entries0546_eq entries0547_eq entries0548_eq entries0549_eq
      model0547

end NavierStokes.Nonuniqueness.Exact.November.Strain
