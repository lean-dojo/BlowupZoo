/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries097
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries098
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner183

/-!
# The rows 780 to 783 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `780` to `783` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0780` to `model0783` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner195_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `780` to `783`.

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

/-- The tests of the row `780` of cells pass on the stored numbers of the rows `779`,
`780`, `781`, `782`. -/
theorem model0780 :
    modelTest 780 0 1410 entries0779 entries0780 entries0781 entries0782 = true := by
  cega

/-- The tests of the row `781` of cells pass on the stored numbers of the rows `780`,
`781`, `782`, `783`. -/
theorem model0781 :
    modelTest 781 0 1410 entries0780 entries0781 entries0782 entries0783 = true := by
  cega

/-- The tests of the row `782` of cells pass on the stored numbers of the rows `781`,
`782`, `783`, `784`. -/
theorem model0782 :
    modelTest 782 0 1410 entries0781 entries0782 entries0783 entries0784 = true := by
  cega

/-- The tests of the row `783` of cells pass on the stored numbers of the rows `782`,
`783`, `784`, `785`. -/
theorem model0783 :
    modelTest 783 0 1410 entries0782 entries0783 entries0784 entries0785 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `780 ≤ j ≤ 783`. -/
theorem inner195_spec (j : ℕ) (ha : 780 ≤ j) (hb : j ≤ 783) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0779_eq entries0780_eq entries0781_eq entries0782_eq
      model0780
  · exact modelTest_of (by decide) entries0780_eq entries0781_eq entries0782_eq entries0783_eq
      model0781
  · exact modelTest_of (by decide) entries0781_eq entries0782_eq entries0783_eq entries0784_eq
      model0782
  · exact modelTest_of (by decide) entries0782_eq entries0783_eq entries0784_eq entries0785_eq
      model0783

end NavierStokes.Nonuniqueness.Exact.November.Strain
