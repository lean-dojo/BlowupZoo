/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries021
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries022
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner031

/-!
# The rows 172 to 175 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `172` to `175` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0172` to `model0175` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner043_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `172` to `175`.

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

/-- The tests of the row `172` of cells pass on the stored numbers of the rows `171`,
`172`, `173`, `174`. -/
theorem model0172 :
    modelTest 172 0 1410 entries0171 entries0172 entries0173 entries0174 = true := by
  cega

/-- The tests of the row `173` of cells pass on the stored numbers of the rows `172`,
`173`, `174`, `175`. -/
theorem model0173 :
    modelTest 173 0 1410 entries0172 entries0173 entries0174 entries0175 = true := by
  cega

/-- The tests of the row `174` of cells pass on the stored numbers of the rows `173`,
`174`, `175`, `176`. -/
theorem model0174 :
    modelTest 174 0 1410 entries0173 entries0174 entries0175 entries0176 = true := by
  cega

/-- The tests of the row `175` of cells pass on the stored numbers of the rows `174`,
`175`, `176`, `177`. -/
theorem model0175 :
    modelTest 175 0 1410 entries0174 entries0175 entries0176 entries0177 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `172 ≤ j ≤ 175`. -/
theorem inner043_spec (j : ℕ) (ha : 172 ≤ j) (hb : j ≤ 175) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0171_eq entries0172_eq entries0173_eq entries0174_eq
      model0172
  · exact modelTest_of (by decide) entries0172_eq entries0173_eq entries0174_eq entries0175_eq
      model0173
  · exact modelTest_of (by decide) entries0173_eq entries0174_eq entries0175_eq entries0176_eq
      model0174
  · exact modelTest_of (by decide) entries0174_eq entries0175_eq entries0176_eq entries0177_eq
      model0175

end NavierStokes.Nonuniqueness.Exact.November.Strain
