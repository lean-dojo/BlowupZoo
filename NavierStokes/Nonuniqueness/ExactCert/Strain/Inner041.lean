/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries020
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries021
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner029

/-!
# The rows 164 to 167 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `164` to `167` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0164` to `model0167` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner041_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `164` to `167`.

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

/-- The tests of the row `164` of cells pass on the stored numbers of the rows `163`,
`164`, `165`, `166`. -/
theorem model0164 :
    modelTest 164 0 1410 entries0163 entries0164 entries0165 entries0166 = true := by
  cega

/-- The tests of the row `165` of cells pass on the stored numbers of the rows `164`,
`165`, `166`, `167`. -/
theorem model0165 :
    modelTest 165 0 1410 entries0164 entries0165 entries0166 entries0167 = true := by
  cega

/-- The tests of the row `166` of cells pass on the stored numbers of the rows `165`,
`166`, `167`, `168`. -/
theorem model0166 :
    modelTest 166 0 1410 entries0165 entries0166 entries0167 entries0168 = true := by
  cega

/-- The tests of the row `167` of cells pass on the stored numbers of the rows `166`,
`167`, `168`, `169`. -/
theorem model0167 :
    modelTest 167 0 1410 entries0166 entries0167 entries0168 entries0169 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `164 ≤ j ≤ 167`. -/
theorem inner041_spec (j : ℕ) (ha : 164 ≤ j) (hb : j ≤ 167) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0163_eq entries0164_eq entries0165_eq entries0166_eq
      model0164
  · exact modelTest_of (by decide) entries0164_eq entries0165_eq entries0166_eq entries0167_eq
      model0165
  · exact modelTest_of (by decide) entries0165_eq entries0166_eq entries0167_eq entries0168_eq
      model0166
  · exact modelTest_of (by decide) entries0166_eq entries0167_eq entries0168_eq entries0169_eq
      model0167

end NavierStokes.Nonuniqueness.Exact.November.Strain
