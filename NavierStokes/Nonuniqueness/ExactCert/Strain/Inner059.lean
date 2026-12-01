/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries029
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries030
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner047

/-!
# The rows 236 to 239 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `236` to `239` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0236` to `model0239` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner059_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `236` to `239`.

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

/-- The tests of the row `236` of cells pass on the stored numbers of the rows `235`,
`236`, `237`, `238`. -/
theorem model0236 :
    modelTest 236 0 1410 entries0235 entries0236 entries0237 entries0238 = true := by
  cega

/-- The tests of the row `237` of cells pass on the stored numbers of the rows `236`,
`237`, `238`, `239`. -/
theorem model0237 :
    modelTest 237 0 1410 entries0236 entries0237 entries0238 entries0239 = true := by
  cega

/-- The tests of the row `238` of cells pass on the stored numbers of the rows `237`,
`238`, `239`, `240`. -/
theorem model0238 :
    modelTest 238 0 1410 entries0237 entries0238 entries0239 entries0240 = true := by
  cega

/-- The tests of the row `239` of cells pass on the stored numbers of the rows `238`,
`239`, `240`, `241`. -/
theorem model0239 :
    modelTest 239 0 1410 entries0238 entries0239 entries0240 entries0241 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `236 ≤ j ≤ 239`. -/
theorem inner059_spec (j : ℕ) (ha : 236 ≤ j) (hb : j ≤ 239) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0235_eq entries0236_eq entries0237_eq entries0238_eq
      model0236
  · exact modelTest_of (by decide) entries0236_eq entries0237_eq entries0238_eq entries0239_eq
      model0237
  · exact modelTest_of (by decide) entries0237_eq entries0238_eq entries0239_eq entries0240_eq
      model0238
  · exact modelTest_of (by decide) entries0238_eq entries0239_eq entries0240_eq entries0241_eq
      model0239

end NavierStokes.Nonuniqueness.Exact.November.Strain
