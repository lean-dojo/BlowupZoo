/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries017
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries018
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner023

/-!
# The rows 140 to 143 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `140` to `143` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0140` to `model0143` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner035_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `140` to `143`.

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

/-- The tests of the row `140` of cells pass on the stored numbers of the rows `139`,
`140`, `141`, `142`. -/
theorem model0140 :
    modelTest 140 0 1410 entries0139 entries0140 entries0141 entries0142 = true := by
  cega

/-- The tests of the row `141` of cells pass on the stored numbers of the rows `140`,
`141`, `142`, `143`. -/
theorem model0141 :
    modelTest 141 0 1410 entries0140 entries0141 entries0142 entries0143 = true := by
  cega

/-- The tests of the row `142` of cells pass on the stored numbers of the rows `141`,
`142`, `143`, `144`. -/
theorem model0142 :
    modelTest 142 0 1410 entries0141 entries0142 entries0143 entries0144 = true := by
  cega

/-- The tests of the row `143` of cells pass on the stored numbers of the rows `142`,
`143`, `144`, `145`. -/
theorem model0143 :
    modelTest 143 0 1410 entries0142 entries0143 entries0144 entries0145 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `140 ≤ j ≤ 143`. -/
theorem inner035_spec (j : ℕ) (ha : 140 ≤ j) (hb : j ≤ 143) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0139_eq entries0140_eq entries0141_eq entries0142_eq
      model0140
  · exact modelTest_of (by decide) entries0140_eq entries0141_eq entries0142_eq entries0143_eq
      model0141
  · exact modelTest_of (by decide) entries0141_eq entries0142_eq entries0143_eq entries0144_eq
      model0142
  · exact modelTest_of (by decide) entries0142_eq entries0143_eq entries0144_eq entries0145_eq
      model0143

end NavierStokes.Nonuniqueness.Exact.November.Strain
