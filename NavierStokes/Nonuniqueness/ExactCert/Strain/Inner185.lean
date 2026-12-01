/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries092
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries093
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner173

/-!
# The rows 740 to 743 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `740` to `743` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0740` to `model0743` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner185_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `740` to `743`.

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

/-- The tests of the row `740` of cells pass on the stored numbers of the rows `739`,
`740`, `741`, `742`. -/
theorem model0740 :
    modelTest 740 0 1410 entries0739 entries0740 entries0741 entries0742 = true := by
  cega

/-- The tests of the row `741` of cells pass on the stored numbers of the rows `740`,
`741`, `742`, `743`. -/
theorem model0741 :
    modelTest 741 0 1410 entries0740 entries0741 entries0742 entries0743 = true := by
  cega

/-- The tests of the row `742` of cells pass on the stored numbers of the rows `741`,
`742`, `743`, `744`. -/
theorem model0742 :
    modelTest 742 0 1410 entries0741 entries0742 entries0743 entries0744 = true := by
  cega

/-- The tests of the row `743` of cells pass on the stored numbers of the rows `742`,
`743`, `744`, `745`. -/
theorem model0743 :
    modelTest 743 0 1410 entries0742 entries0743 entries0744 entries0745 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `740 ≤ j ≤ 743`. -/
theorem inner185_spec (j : ℕ) (ha : 740 ≤ j) (hb : j ≤ 743) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0739_eq entries0740_eq entries0741_eq entries0742_eq
      model0740
  · exact modelTest_of (by decide) entries0740_eq entries0741_eq entries0742_eq entries0743_eq
      model0741
  · exact modelTest_of (by decide) entries0741_eq entries0742_eq entries0743_eq entries0744_eq
      model0742
  · exact modelTest_of (by decide) entries0742_eq entries0743_eq entries0744_eq entries0745_eq
      model0743

end NavierStokes.Nonuniqueness.Exact.November.Strain
