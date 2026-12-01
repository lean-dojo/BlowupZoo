/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries020
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries021
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner030

/-!
# The rows 168 to 171 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `168` to `171` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0168` to `model0171` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner042_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `168` to `171`.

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

/-- The tests of the row `168` of cells pass on the stored numbers of the rows `167`,
`168`, `169`, `170`. -/
theorem model0168 :
    modelTest 168 0 1410 entries0167 entries0168 entries0169 entries0170 = true := by
  cega

/-- The tests of the row `169` of cells pass on the stored numbers of the rows `168`,
`169`, `170`, `171`. -/
theorem model0169 :
    modelTest 169 0 1410 entries0168 entries0169 entries0170 entries0171 = true := by
  cega

/-- The tests of the row `170` of cells pass on the stored numbers of the rows `169`,
`170`, `171`, `172`. -/
theorem model0170 :
    modelTest 170 0 1410 entries0169 entries0170 entries0171 entries0172 = true := by
  cega

/-- The tests of the row `171` of cells pass on the stored numbers of the rows `170`,
`171`, `172`, `173`. -/
theorem model0171 :
    modelTest 171 0 1410 entries0170 entries0171 entries0172 entries0173 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `168 ≤ j ≤ 171`. -/
theorem inner042_spec (j : ℕ) (ha : 168 ≤ j) (hb : j ≤ 171) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0167_eq entries0168_eq entries0169_eq entries0170_eq
      model0168
  · exact modelTest_of (by decide) entries0168_eq entries0169_eq entries0170_eq entries0171_eq
      model0169
  · exact modelTest_of (by decide) entries0169_eq entries0170_eq entries0171_eq entries0172_eq
      model0170
  · exact modelTest_of (by decide) entries0170_eq entries0171_eq entries0172_eq entries0173_eq
      model0171

end NavierStokes.Nonuniqueness.Exact.November.Strain
