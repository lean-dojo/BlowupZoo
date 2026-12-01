/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries019
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries020
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner027

/-!
# The rows 156 to 159 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `156` to `159` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0156` to `model0159` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner039_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `156` to `159`.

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

/-- The tests of the row `156` of cells pass on the stored numbers of the rows `155`,
`156`, `157`, `158`. -/
theorem model0156 :
    modelTest 156 0 1410 entries0155 entries0156 entries0157 entries0158 = true := by
  cega

/-- The tests of the row `157` of cells pass on the stored numbers of the rows `156`,
`157`, `158`, `159`. -/
theorem model0157 :
    modelTest 157 0 1410 entries0156 entries0157 entries0158 entries0159 = true := by
  cega

/-- The tests of the row `158` of cells pass on the stored numbers of the rows `157`,
`158`, `159`, `160`. -/
theorem model0158 :
    modelTest 158 0 1410 entries0157 entries0158 entries0159 entries0160 = true := by
  cega

/-- The tests of the row `159` of cells pass on the stored numbers of the rows `158`,
`159`, `160`, `161`. -/
theorem model0159 :
    modelTest 159 0 1410 entries0158 entries0159 entries0160 entries0161 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `156 ≤ j ≤ 159`. -/
theorem inner039_spec (j : ℕ) (ha : 156 ≤ j) (hb : j ≤ 159) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0155_eq entries0156_eq entries0157_eq entries0158_eq
      model0156
  · exact modelTest_of (by decide) entries0156_eq entries0157_eq entries0158_eq entries0159_eq
      model0157
  · exact modelTest_of (by decide) entries0157_eq entries0158_eq entries0159_eq entries0160_eq
      model0158
  · exact modelTest_of (by decide) entries0158_eq entries0159_eq entries0160_eq entries0161_eq
      model0159

end NavierStokes.Nonuniqueness.Exact.November.Strain
