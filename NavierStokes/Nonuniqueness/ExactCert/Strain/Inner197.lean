/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries098
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries099
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner185

/-!
# The rows 788 to 791 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `788` to `791` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0788` to `model0791` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner197_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `788` to `791`.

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

/-- The tests of the row `788` of cells pass on the stored numbers of the rows `787`,
`788`, `789`, `790`. -/
theorem model0788 :
    modelTest 788 0 1410 entries0787 entries0788 entries0789 entries0790 = true := by
  cega

/-- The tests of the row `789` of cells pass on the stored numbers of the rows `788`,
`789`, `790`, `791`. -/
theorem model0789 :
    modelTest 789 0 1410 entries0788 entries0789 entries0790 entries0791 = true := by
  cega

/-- The tests of the row `790` of cells pass on the stored numbers of the rows `789`,
`790`, `791`, `792`. -/
theorem model0790 :
    modelTest 790 0 1410 entries0789 entries0790 entries0791 entries0792 = true := by
  cega

/-- The tests of the row `791` of cells pass on the stored numbers of the rows `790`,
`791`, `792`, `793`. -/
theorem model0791 :
    modelTest 791 0 1410 entries0790 entries0791 entries0792 entries0793 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `788 ≤ j ≤ 791`. -/
theorem inner197_spec (j : ℕ) (ha : 788 ≤ j) (hb : j ≤ 791) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0787_eq entries0788_eq entries0789_eq entries0790_eq
      model0788
  · exact modelTest_of (by decide) entries0788_eq entries0789_eq entries0790_eq entries0791_eq
      model0789
  · exact modelTest_of (by decide) entries0789_eq entries0790_eq entries0791_eq entries0792_eq
      model0790
  · exact modelTest_of (by decide) entries0790_eq entries0791_eq entries0792_eq entries0793_eq
      model0791

end NavierStokes.Nonuniqueness.Exact.November.Strain
