/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries093
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries094
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner175

/-!
# The rows 748 to 751 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `748` to `751` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0748` to `model0751` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner187_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `748` to `751`.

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

/-- The tests of the row `748` of cells pass on the stored numbers of the rows `747`,
`748`, `749`, `750`. -/
theorem model0748 :
    modelTest 748 0 1410 entries0747 entries0748 entries0749 entries0750 = true := by
  cega

/-- The tests of the row `749` of cells pass on the stored numbers of the rows `748`,
`749`, `750`, `751`. -/
theorem model0749 :
    modelTest 749 0 1410 entries0748 entries0749 entries0750 entries0751 = true := by
  cega

/-- The tests of the row `750` of cells pass on the stored numbers of the rows `749`,
`750`, `751`, `752`. -/
theorem model0750 :
    modelTest 750 0 1410 entries0749 entries0750 entries0751 entries0752 = true := by
  cega

/-- The tests of the row `751` of cells pass on the stored numbers of the rows `750`,
`751`, `752`, `753`. -/
theorem model0751 :
    modelTest 751 0 1410 entries0750 entries0751 entries0752 entries0753 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `748 ≤ j ≤ 751`. -/
theorem inner187_spec (j : ℕ) (ha : 748 ≤ j) (hb : j ≤ 751) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0747_eq entries0748_eq entries0749_eq entries0750_eq
      model0748
  · exact modelTest_of (by decide) entries0748_eq entries0749_eq entries0750_eq entries0751_eq
      model0749
  · exact modelTest_of (by decide) entries0749_eq entries0750_eq entries0751_eq entries0752_eq
      model0750
  · exact modelTest_of (by decide) entries0750_eq entries0751_eq entries0752_eq entries0753_eq
      model0751

end NavierStokes.Nonuniqueness.Exact.November.Strain
