/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries106
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries107
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner201

/-!
# The rows 852 to 855 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `852` to `855` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0852` to `model0855` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner213_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `852` to `855`.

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

/-- The tests of the row `852` of cells pass on the stored numbers of the rows `851`,
`852`, `853`, `854`. -/
theorem model0852 :
    modelTest 852 0 1410 entries0851 entries0852 entries0853 entries0854 = true := by
  cega

/-- The tests of the row `853` of cells pass on the stored numbers of the rows `852`,
`853`, `854`, `855`. -/
theorem model0853 :
    modelTest 853 0 1410 entries0852 entries0853 entries0854 entries0855 = true := by
  cega

/-- The tests of the row `854` of cells pass on the stored numbers of the rows `853`,
`854`, `855`, `856`. -/
theorem model0854 :
    modelTest 854 0 1410 entries0853 entries0854 entries0855 entries0856 = true := by
  cega

/-- The tests of the row `855` of cells pass on the stored numbers of the rows `854`,
`855`, `856`, `857`. -/
theorem model0855 :
    modelTest 855 0 1410 entries0854 entries0855 entries0856 entries0857 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `852 ≤ j ≤ 855`. -/
theorem inner213_spec (j : ℕ) (ha : 852 ≤ j) (hb : j ≤ 855) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0851_eq entries0852_eq entries0853_eq entries0854_eq
      model0852
  · exact modelTest_of (by decide) entries0852_eq entries0853_eq entries0854_eq entries0855_eq
      model0853
  · exact modelTest_of (by decide) entries0853_eq entries0854_eq entries0855_eq entries0856_eq
      model0854
  · exact modelTest_of (by decide) entries0854_eq entries0855_eq entries0856_eq entries0857_eq
      model0855

end NavierStokes.Nonuniqueness.Exact.November.Strain
