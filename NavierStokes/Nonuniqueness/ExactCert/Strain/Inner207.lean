/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries103
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries104
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner195

/-!
# The rows 828 to 831 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `828` to `831` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0828` to `model0831` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner207_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `828` to `831`.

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

/-- The tests of the row `828` of cells pass on the stored numbers of the rows `827`,
`828`, `829`, `830`. -/
theorem model0828 :
    modelTest 828 0 1410 entries0827 entries0828 entries0829 entries0830 = true := by
  cega

/-- The tests of the row `829` of cells pass on the stored numbers of the rows `828`,
`829`, `830`, `831`. -/
theorem model0829 :
    modelTest 829 0 1410 entries0828 entries0829 entries0830 entries0831 = true := by
  cega

/-- The tests of the row `830` of cells pass on the stored numbers of the rows `829`,
`830`, `831`, `832`. -/
theorem model0830 :
    modelTest 830 0 1410 entries0829 entries0830 entries0831 entries0832 = true := by
  cega

/-- The tests of the row `831` of cells pass on the stored numbers of the rows `830`,
`831`, `832`, `833`. -/
theorem model0831 :
    modelTest 831 0 1410 entries0830 entries0831 entries0832 entries0833 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `828 ≤ j ≤ 831`. -/
theorem inner207_spec (j : ℕ) (ha : 828 ≤ j) (hb : j ≤ 831) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0827_eq entries0828_eq entries0829_eq entries0830_eq
      model0828
  · exact modelTest_of (by decide) entries0828_eq entries0829_eq entries0830_eq entries0831_eq
      model0829
  · exact modelTest_of (by decide) entries0829_eq entries0830_eq entries0831_eq entries0832_eq
      model0830
  · exact modelTest_of (by decide) entries0830_eq entries0831_eq entries0832_eq entries0833_eq
      model0831

end NavierStokes.Nonuniqueness.Exact.November.Strain
