/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries084
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries085
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner157

/-!
# The rows 676 to 679 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `676` to `679` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0676` to `model0679` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner169_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `676` to `679`.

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

/-- The tests of the row `676` of cells pass on the stored numbers of the rows `675`,
`676`, `677`, `678`. -/
theorem model0676 :
    modelTest 676 0 1410 entries0675 entries0676 entries0677 entries0678 = true := by
  cega

/-- The tests of the row `677` of cells pass on the stored numbers of the rows `676`,
`677`, `678`, `679`. -/
theorem model0677 :
    modelTest 677 0 1410 entries0676 entries0677 entries0678 entries0679 = true := by
  cega

/-- The tests of the row `678` of cells pass on the stored numbers of the rows `677`,
`678`, `679`, `680`. -/
theorem model0678 :
    modelTest 678 0 1410 entries0677 entries0678 entries0679 entries0680 = true := by
  cega

/-- The tests of the row `679` of cells pass on the stored numbers of the rows `678`,
`679`, `680`, `681`. -/
theorem model0679 :
    modelTest 679 0 1410 entries0678 entries0679 entries0680 entries0681 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `676 ≤ j ≤ 679`. -/
theorem inner169_spec (j : ℕ) (ha : 676 ≤ j) (hb : j ≤ 679) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0675_eq entries0676_eq entries0677_eq entries0678_eq
      model0676
  · exact modelTest_of (by decide) entries0676_eq entries0677_eq entries0678_eq entries0679_eq
      model0677
  · exact modelTest_of (by decide) entries0677_eq entries0678_eq entries0679_eq entries0680_eq
      model0678
  · exact modelTest_of (by decide) entries0678_eq entries0679_eq entries0680_eq entries0681_eq
      model0679

end NavierStokes.Nonuniqueness.Exact.November.Strain
