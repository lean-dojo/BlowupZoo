/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries010
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries011
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner009

/-!
# The rows 84 to 87 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `84` to `87` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0084` to `model0087` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner021_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `84` to `87`.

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

/-- The tests of the row `84` of cells pass on the stored numbers of the rows `83`,
`84`, `85`, `86`. -/
theorem model0084 :
    modelTest 84 0 1410 entries0083 entries0084 entries0085 entries0086 = true := by
  cega

/-- The tests of the row `85` of cells pass on the stored numbers of the rows `84`,
`85`, `86`, `87`. -/
theorem model0085 :
    modelTest 85 0 1410 entries0084 entries0085 entries0086 entries0087 = true := by
  cega

/-- The tests of the row `86` of cells pass on the stored numbers of the rows `85`,
`86`, `87`, `88`. -/
theorem model0086 :
    modelTest 86 0 1410 entries0085 entries0086 entries0087 entries0088 = true := by
  cega

/-- The tests of the row `87` of cells pass on the stored numbers of the rows `86`,
`87`, `88`, `89`. -/
theorem model0087 :
    modelTest 87 0 1410 entries0086 entries0087 entries0088 entries0089 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `84 ≤ j ≤ 87`. -/
theorem inner021_spec (j : ℕ) (ha : 84 ≤ j) (hb : j ≤ 87) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0083_eq entries0084_eq entries0085_eq entries0086_eq
      model0084
  · exact modelTest_of (by decide) entries0084_eq entries0085_eq entries0086_eq entries0087_eq
      model0085
  · exact modelTest_of (by decide) entries0085_eq entries0086_eq entries0087_eq entries0088_eq
      model0086
  · exact modelTest_of (by decide) entries0086_eq entries0087_eq entries0088_eq entries0089_eq
      model0087

end NavierStokes.Nonuniqueness.Exact.November.Strain
