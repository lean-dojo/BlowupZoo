/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries083
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries084
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner155

/-!
# The rows 668 to 671 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `668` to `671` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0668` to `model0671` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner167_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `668` to `671`.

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

/-- The tests of the row `668` of cells pass on the stored numbers of the rows `667`,
`668`, `669`, `670`. -/
theorem model0668 :
    modelTest 668 0 1410 entries0667 entries0668 entries0669 entries0670 = true := by
  cega

/-- The tests of the row `669` of cells pass on the stored numbers of the rows `668`,
`669`, `670`, `671`. -/
theorem model0669 :
    modelTest 669 0 1410 entries0668 entries0669 entries0670 entries0671 = true := by
  cega

/-- The tests of the row `670` of cells pass on the stored numbers of the rows `669`,
`670`, `671`, `672`. -/
theorem model0670 :
    modelTest 670 0 1410 entries0669 entries0670 entries0671 entries0672 = true := by
  cega

/-- The tests of the row `671` of cells pass on the stored numbers of the rows `670`,
`671`, `672`, `673`. -/
theorem model0671 :
    modelTest 671 0 1410 entries0670 entries0671 entries0672 entries0673 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `668 ≤ j ≤ 671`. -/
theorem inner167_spec (j : ℕ) (ha : 668 ≤ j) (hb : j ≤ 671) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0667_eq entries0668_eq entries0669_eq entries0670_eq
      model0668
  · exact modelTest_of (by decide) entries0668_eq entries0669_eq entries0670_eq entries0671_eq
      model0669
  · exact modelTest_of (by decide) entries0669_eq entries0670_eq entries0671_eq entries0672_eq
      model0670
  · exact modelTest_of (by decide) entries0670_eq entries0671_eq entries0672_eq entries0673_eq
      model0671

end NavierStokes.Nonuniqueness.Exact.November.Strain
