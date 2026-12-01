/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries037
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries038
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner063

/-!
# The rows 300 to 303 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `300` to `303` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0300` to `model0303` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner075_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `300` to `303`.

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

/-- The tests of the row `300` of cells pass on the stored numbers of the rows `299`,
`300`, `301`, `302`. -/
theorem model0300 :
    modelTest 300 0 1410 entries0299 entries0300 entries0301 entries0302 = true := by
  cega

/-- The tests of the row `301` of cells pass on the stored numbers of the rows `300`,
`301`, `302`, `303`. -/
theorem model0301 :
    modelTest 301 0 1410 entries0300 entries0301 entries0302 entries0303 = true := by
  cega

/-- The tests of the row `302` of cells pass on the stored numbers of the rows `301`,
`302`, `303`, `304`. -/
theorem model0302 :
    modelTest 302 0 1410 entries0301 entries0302 entries0303 entries0304 = true := by
  cega

/-- The tests of the row `303` of cells pass on the stored numbers of the rows `302`,
`303`, `304`, `305`. -/
theorem model0303 :
    modelTest 303 0 1410 entries0302 entries0303 entries0304 entries0305 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `300 ≤ j ≤ 303`. -/
theorem inner075_spec (j : ℕ) (ha : 300 ≤ j) (hb : j ≤ 303) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0299_eq entries0300_eq entries0301_eq entries0302_eq
      model0300
  · exact modelTest_of (by decide) entries0300_eq entries0301_eq entries0302_eq entries0303_eq
      model0301
  · exact modelTest_of (by decide) entries0301_eq entries0302_eq entries0303_eq entries0304_eq
      model0302
  · exact modelTest_of (by decide) entries0302_eq entries0303_eq entries0304_eq entries0305_eq
      model0303

end NavierStokes.Nonuniqueness.Exact.November.Strain
