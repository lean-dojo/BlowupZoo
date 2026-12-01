/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries019
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries020
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner028

/-!
# The rows 160 to 163 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `160` to `163` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0160` to `model0163` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner040_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `160` to `163`.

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

/-- The tests of the row `160` of cells pass on the stored numbers of the rows `159`,
`160`, `161`, `162`. -/
theorem model0160 :
    modelTest 160 0 1410 entries0159 entries0160 entries0161 entries0162 = true := by
  cega

/-- The tests of the row `161` of cells pass on the stored numbers of the rows `160`,
`161`, `162`, `163`. -/
theorem model0161 :
    modelTest 161 0 1410 entries0160 entries0161 entries0162 entries0163 = true := by
  cega

/-- The tests of the row `162` of cells pass on the stored numbers of the rows `161`,
`162`, `163`, `164`. -/
theorem model0162 :
    modelTest 162 0 1410 entries0161 entries0162 entries0163 entries0164 = true := by
  cega

/-- The tests of the row `163` of cells pass on the stored numbers of the rows `162`,
`163`, `164`, `165`. -/
theorem model0163 :
    modelTest 163 0 1410 entries0162 entries0163 entries0164 entries0165 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `160 ≤ j ≤ 163`. -/
theorem inner040_spec (j : ℕ) (ha : 160 ≤ j) (hb : j ≤ 163) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0159_eq entries0160_eq entries0161_eq entries0162_eq
      model0160
  · exact modelTest_of (by decide) entries0160_eq entries0161_eq entries0162_eq entries0163_eq
      model0161
  · exact modelTest_of (by decide) entries0161_eq entries0162_eq entries0163_eq entries0164_eq
      model0162
  · exact modelTest_of (by decide) entries0162_eq entries0163_eq entries0164_eq entries0165_eq
      model0163

end NavierStokes.Nonuniqueness.Exact.November.Strain
