/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries018
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries019
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner026

/-!
# The rows 152 to 155 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `152` to `155` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0152` to `model0155` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner038_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `152` to `155`.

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

/-- The tests of the row `152` of cells pass on the stored numbers of the rows `151`,
`152`, `153`, `154`. -/
theorem model0152 :
    modelTest 152 0 1410 entries0151 entries0152 entries0153 entries0154 = true := by
  cega

/-- The tests of the row `153` of cells pass on the stored numbers of the rows `152`,
`153`, `154`, `155`. -/
theorem model0153 :
    modelTest 153 0 1410 entries0152 entries0153 entries0154 entries0155 = true := by
  cega

/-- The tests of the row `154` of cells pass on the stored numbers of the rows `153`,
`154`, `155`, `156`. -/
theorem model0154 :
    modelTest 154 0 1410 entries0153 entries0154 entries0155 entries0156 = true := by
  cega

/-- The tests of the row `155` of cells pass on the stored numbers of the rows `154`,
`155`, `156`, `157`. -/
theorem model0155 :
    modelTest 155 0 1410 entries0154 entries0155 entries0156 entries0157 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `152 ≤ j ≤ 155`. -/
theorem inner038_spec (j : ℕ) (ha : 152 ≤ j) (hb : j ≤ 155) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0151_eq entries0152_eq entries0153_eq entries0154_eq
      model0152
  · exact modelTest_of (by decide) entries0152_eq entries0153_eq entries0154_eq entries0155_eq
      model0153
  · exact modelTest_of (by decide) entries0153_eq entries0154_eq entries0155_eq entries0156_eq
      model0154
  · exact modelTest_of (by decide) entries0154_eq entries0155_eq entries0156_eq entries0157_eq
      model0155

end NavierStokes.Nonuniqueness.Exact.November.Strain
