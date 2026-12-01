/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries101
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries102
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner192

/-!
# The rows 816 to 819 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `816` to `819` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0816` to `model0819` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner204_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `816` to `819`.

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

/-- The tests of the row `816` of cells pass on the stored numbers of the rows `815`,
`816`, `817`, `818`. -/
theorem model0816 :
    modelTest 816 0 1410 entries0815 entries0816 entries0817 entries0818 = true := by
  cega

/-- The tests of the row `817` of cells pass on the stored numbers of the rows `816`,
`817`, `818`, `819`. -/
theorem model0817 :
    modelTest 817 0 1410 entries0816 entries0817 entries0818 entries0819 = true := by
  cega

/-- The tests of the row `818` of cells pass on the stored numbers of the rows `817`,
`818`, `819`, `820`. -/
theorem model0818 :
    modelTest 818 0 1410 entries0817 entries0818 entries0819 entries0820 = true := by
  cega

/-- The tests of the row `819` of cells pass on the stored numbers of the rows `818`,
`819`, `820`, `821`. -/
theorem model0819 :
    modelTest 819 0 1410 entries0818 entries0819 entries0820 entries0821 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `816 ≤ j ≤ 819`. -/
theorem inner204_spec (j : ℕ) (ha : 816 ≤ j) (hb : j ≤ 819) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0815_eq entries0816_eq entries0817_eq entries0818_eq
      model0816
  · exact modelTest_of (by decide) entries0816_eq entries0817_eq entries0818_eq entries0819_eq
      model0817
  · exact modelTest_of (by decide) entries0817_eq entries0818_eq entries0819_eq entries0820_eq
      model0818
  · exact modelTest_of (by decide) entries0818_eq entries0819_eq entries0820_eq entries0821_eq
      model0819

end NavierStokes.Nonuniqueness.Exact.November.Strain
