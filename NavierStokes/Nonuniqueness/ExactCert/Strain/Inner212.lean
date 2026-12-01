/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries105
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries106
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner200

/-!
# The rows 848 to 851 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `848` to `851` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0848` to `model0851` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner212_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `848` to `851`.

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

/-- The tests of the row `848` of cells pass on the stored numbers of the rows `847`,
`848`, `849`, `850`. -/
theorem model0848 :
    modelTest 848 0 1410 entries0847 entries0848 entries0849 entries0850 = true := by
  cega

/-- The tests of the row `849` of cells pass on the stored numbers of the rows `848`,
`849`, `850`, `851`. -/
theorem model0849 :
    modelTest 849 0 1410 entries0848 entries0849 entries0850 entries0851 = true := by
  cega

/-- The tests of the row `850` of cells pass on the stored numbers of the rows `849`,
`850`, `851`, `852`. -/
theorem model0850 :
    modelTest 850 0 1410 entries0849 entries0850 entries0851 entries0852 = true := by
  cega

/-- The tests of the row `851` of cells pass on the stored numbers of the rows `850`,
`851`, `852`, `853`. -/
theorem model0851 :
    modelTest 851 0 1410 entries0850 entries0851 entries0852 entries0853 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `848 ≤ j ≤ 851`. -/
theorem inner212_spec (j : ℕ) (ha : 848 ≤ j) (hb : j ≤ 851) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0847_eq entries0848_eq entries0849_eq entries0850_eq
      model0848
  · exact modelTest_of (by decide) entries0848_eq entries0849_eq entries0850_eq entries0851_eq
      model0849
  · exact modelTest_of (by decide) entries0849_eq entries0850_eq entries0851_eq entries0852_eq
      model0850
  · exact modelTest_of (by decide) entries0850_eq entries0851_eq entries0852_eq entries0853_eq
      model0851

end NavierStokes.Nonuniqueness.Exact.November.Strain
