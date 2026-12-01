/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries009
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries010
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner007

/-!
# The rows 76 to 79 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `76` to `79` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0076` to `model0079` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner019_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `76` to `79`.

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

/-- The tests of the row `76` of cells pass on the stored numbers of the rows `75`,
`76`, `77`, `78`. -/
theorem model0076 :
    modelTest 76 0 1410 entries0075 entries0076 entries0077 entries0078 = true := by
  cega

/-- The tests of the row `77` of cells pass on the stored numbers of the rows `76`,
`77`, `78`, `79`. -/
theorem model0077 :
    modelTest 77 0 1410 entries0076 entries0077 entries0078 entries0079 = true := by
  cega

/-- The tests of the row `78` of cells pass on the stored numbers of the rows `77`,
`78`, `79`, `80`. -/
theorem model0078 :
    modelTest 78 0 1410 entries0077 entries0078 entries0079 entries0080 = true := by
  cega

/-- The tests of the row `79` of cells pass on the stored numbers of the rows `78`,
`79`, `80`, `81`. -/
theorem model0079 :
    modelTest 79 0 1410 entries0078 entries0079 entries0080 entries0081 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `76 ≤ j ≤ 79`. -/
theorem inner019_spec (j : ℕ) (ha : 76 ≤ j) (hb : j ≤ 79) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0075_eq entries0076_eq entries0077_eq entries0078_eq
      model0076
  · exact modelTest_of (by decide) entries0076_eq entries0077_eq entries0078_eq entries0079_eq
      model0077
  · exact modelTest_of (by decide) entries0077_eq entries0078_eq entries0079_eq entries0080_eq
      model0078
  · exact modelTest_of (by decide) entries0078_eq entries0079_eq entries0080_eq entries0081_eq
      model0079

end NavierStokes.Nonuniqueness.Exact.November.Strain
