/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries080
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries081
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner149

/-!
# The rows 644 to 647 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `644` to `647` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0644` to `model0647` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner161_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `644` to `647`.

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

/-- The tests of the row `644` of cells pass on the stored numbers of the rows `643`,
`644`, `645`, `646`. -/
theorem model0644 :
    modelTest 644 0 1410 entries0643 entries0644 entries0645 entries0646 = true := by
  cega

/-- The tests of the row `645` of cells pass on the stored numbers of the rows `644`,
`645`, `646`, `647`. -/
theorem model0645 :
    modelTest 645 0 1410 entries0644 entries0645 entries0646 entries0647 = true := by
  cega

/-- The tests of the row `646` of cells pass on the stored numbers of the rows `645`,
`646`, `647`, `648`. -/
theorem model0646 :
    modelTest 646 0 1410 entries0645 entries0646 entries0647 entries0648 = true := by
  cega

/-- The tests of the row `647` of cells pass on the stored numbers of the rows `646`,
`647`, `648`, `649`. -/
theorem model0647 :
    modelTest 647 0 1410 entries0646 entries0647 entries0648 entries0649 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `644 ≤ j ≤ 647`. -/
theorem inner161_spec (j : ℕ) (ha : 644 ≤ j) (hb : j ≤ 647) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0643_eq entries0644_eq entries0645_eq entries0646_eq
      model0644
  · exact modelTest_of (by decide) entries0644_eq entries0645_eq entries0646_eq entries0647_eq
      model0645
  · exact modelTest_of (by decide) entries0645_eq entries0646_eq entries0647_eq entries0648_eq
      model0646
  · exact modelTest_of (by decide) entries0646_eq entries0647_eq entries0648_eq entries0649_eq
      model0647

end NavierStokes.Nonuniqueness.Exact.November.Strain
