/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries032
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries033
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner053

/-!
# The rows 260 to 263 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `260` to `263` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0260` to `model0263` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner065_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `260` to `263`.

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

/-- The tests of the row `260` of cells pass on the stored numbers of the rows `259`,
`260`, `261`, `262`. -/
theorem model0260 :
    modelTest 260 0 1410 entries0259 entries0260 entries0261 entries0262 = true := by
  cega

/-- The tests of the row `261` of cells pass on the stored numbers of the rows `260`,
`261`, `262`, `263`. -/
theorem model0261 :
    modelTest 261 0 1410 entries0260 entries0261 entries0262 entries0263 = true := by
  cega

/-- The tests of the row `262` of cells pass on the stored numbers of the rows `261`,
`262`, `263`, `264`. -/
theorem model0262 :
    modelTest 262 0 1410 entries0261 entries0262 entries0263 entries0264 = true := by
  cega

/-- The tests of the row `263` of cells pass on the stored numbers of the rows `262`,
`263`, `264`, `265`. -/
theorem model0263 :
    modelTest 263 0 1410 entries0262 entries0263 entries0264 entries0265 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `260 ≤ j ≤ 263`. -/
theorem inner065_spec (j : ℕ) (ha : 260 ≤ j) (hb : j ≤ 263) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0259_eq entries0260_eq entries0261_eq entries0262_eq
      model0260
  · exact modelTest_of (by decide) entries0260_eq entries0261_eq entries0262_eq entries0263_eq
      model0261
  · exact modelTest_of (by decide) entries0261_eq entries0262_eq entries0263_eq entries0264_eq
      model0262
  · exact modelTest_of (by decide) entries0262_eq entries0263_eq entries0264_eq entries0265_eq
      model0263

end NavierStokes.Nonuniqueness.Exact.November.Strain
