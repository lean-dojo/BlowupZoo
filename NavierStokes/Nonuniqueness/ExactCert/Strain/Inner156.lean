/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries077
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries078
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner144

/-!
# The rows 624 to 627 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `624` to `627` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0624` to `model0627` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner156_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `624` to `627`.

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

/-- The tests of the row `624` of cells pass on the stored numbers of the rows `623`,
`624`, `625`, `626`. -/
theorem model0624 :
    modelTest 624 0 1410 entries0623 entries0624 entries0625 entries0626 = true := by
  cega

/-- The tests of the row `625` of cells pass on the stored numbers of the rows `624`,
`625`, `626`, `627`. -/
theorem model0625 :
    modelTest 625 0 1410 entries0624 entries0625 entries0626 entries0627 = true := by
  cega

/-- The tests of the row `626` of cells pass on the stored numbers of the rows `625`,
`626`, `627`, `628`. -/
theorem model0626 :
    modelTest 626 0 1410 entries0625 entries0626 entries0627 entries0628 = true := by
  cega

/-- The tests of the row `627` of cells pass on the stored numbers of the rows `626`,
`627`, `628`, `629`. -/
theorem model0627 :
    modelTest 627 0 1410 entries0626 entries0627 entries0628 entries0629 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `624 ≤ j ≤ 627`. -/
theorem inner156_spec (j : ℕ) (ha : 624 ≤ j) (hb : j ≤ 627) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0623_eq entries0624_eq entries0625_eq entries0626_eq
      model0624
  · exact modelTest_of (by decide) entries0624_eq entries0625_eq entries0626_eq entries0627_eq
      model0625
  · exact modelTest_of (by decide) entries0625_eq entries0626_eq entries0627_eq entries0628_eq
      model0626
  · exact modelTest_of (by decide) entries0626_eq entries0627_eq entries0628_eq entries0629_eq
      model0627

end NavierStokes.Nonuniqueness.Exact.November.Strain
