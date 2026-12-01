/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries091
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries092
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner172

/-!
# The rows 736 to 739 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `736` to `739` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0736` to `model0739` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner184_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `736` to `739`.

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

/-- The tests of the row `736` of cells pass on the stored numbers of the rows `735`,
`736`, `737`, `738`. -/
theorem model0736 :
    modelTest 736 0 1410 entries0735 entries0736 entries0737 entries0738 = true := by
  cega

/-- The tests of the row `737` of cells pass on the stored numbers of the rows `736`,
`737`, `738`, `739`. -/
theorem model0737 :
    modelTest 737 0 1410 entries0736 entries0737 entries0738 entries0739 = true := by
  cega

/-- The tests of the row `738` of cells pass on the stored numbers of the rows `737`,
`738`, `739`, `740`. -/
theorem model0738 :
    modelTest 738 0 1410 entries0737 entries0738 entries0739 entries0740 = true := by
  cega

/-- The tests of the row `739` of cells pass on the stored numbers of the rows `738`,
`739`, `740`, `741`. -/
theorem model0739 :
    modelTest 739 0 1410 entries0738 entries0739 entries0740 entries0741 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `736 ≤ j ≤ 739`. -/
theorem inner184_spec (j : ℕ) (ha : 736 ≤ j) (hb : j ≤ 739) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0735_eq entries0736_eq entries0737_eq entries0738_eq
      model0736
  · exact modelTest_of (by decide) entries0736_eq entries0737_eq entries0738_eq entries0739_eq
      model0737
  · exact modelTest_of (by decide) entries0737_eq entries0738_eq entries0739_eq entries0740_eq
      model0738
  · exact modelTest_of (by decide) entries0738_eq entries0739_eq entries0740_eq entries0741_eq
      model0739

end NavierStokes.Nonuniqueness.Exact.November.Strain
