/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries009
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries010
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner008

/-!
# The rows 80 to 83 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `80` to `83` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0080` to `model0083` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner020_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `80` to `83`.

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

/-- The tests of the row `80` of cells pass on the stored numbers of the rows `79`,
`80`, `81`, `82`. -/
theorem model0080 :
    modelTest 80 0 1410 entries0079 entries0080 entries0081 entries0082 = true := by
  cega

/-- The tests of the row `81` of cells pass on the stored numbers of the rows `80`,
`81`, `82`, `83`. -/
theorem model0081 :
    modelTest 81 0 1410 entries0080 entries0081 entries0082 entries0083 = true := by
  cega

/-- The tests of the row `82` of cells pass on the stored numbers of the rows `81`,
`82`, `83`, `84`. -/
theorem model0082 :
    modelTest 82 0 1410 entries0081 entries0082 entries0083 entries0084 = true := by
  cega

/-- The tests of the row `83` of cells pass on the stored numbers of the rows `82`,
`83`, `84`, `85`. -/
theorem model0083 :
    modelTest 83 0 1410 entries0082 entries0083 entries0084 entries0085 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `80 ≤ j ≤ 83`. -/
theorem inner020_spec (j : ℕ) (ha : 80 ≤ j) (hb : j ≤ 83) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0079_eq entries0080_eq entries0081_eq entries0082_eq
      model0080
  · exact modelTest_of (by decide) entries0080_eq entries0081_eq entries0082_eq entries0083_eq
      model0081
  · exact modelTest_of (by decide) entries0081_eq entries0082_eq entries0083_eq entries0084_eq
      model0082
  · exact modelTest_of (by decide) entries0082_eq entries0083_eq entries0084_eq entries0085_eq
      model0083

end NavierStokes.Nonuniqueness.Exact.November.Strain
