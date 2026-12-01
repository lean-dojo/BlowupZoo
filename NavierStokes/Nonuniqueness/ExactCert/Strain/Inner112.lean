/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries055
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries056
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner100

/-!
# The rows 448 to 451 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `448` to `451` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0448` to `model0451` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner112_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `448` to `451`.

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

/-- The tests of the row `448` of cells pass on the stored numbers of the rows `447`,
`448`, `449`, `450`. -/
theorem model0448 :
    modelTest 448 0 1410 entries0447 entries0448 entries0449 entries0450 = true := by
  cega

/-- The tests of the row `449` of cells pass on the stored numbers of the rows `448`,
`449`, `450`, `451`. -/
theorem model0449 :
    modelTest 449 0 1410 entries0448 entries0449 entries0450 entries0451 = true := by
  cega

/-- The tests of the row `450` of cells pass on the stored numbers of the rows `449`,
`450`, `451`, `452`. -/
theorem model0450 :
    modelTest 450 0 1410 entries0449 entries0450 entries0451 entries0452 = true := by
  cega

/-- The tests of the row `451` of cells pass on the stored numbers of the rows `450`,
`451`, `452`, `453`. -/
theorem model0451 :
    modelTest 451 0 1410 entries0450 entries0451 entries0452 entries0453 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `448 ≤ j ≤ 451`. -/
theorem inner112_spec (j : ℕ) (ha : 448 ≤ j) (hb : j ≤ 451) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0447_eq entries0448_eq entries0449_eq entries0450_eq
      model0448
  · exact modelTest_of (by decide) entries0448_eq entries0449_eq entries0450_eq entries0451_eq
      model0449
  · exact modelTest_of (by decide) entries0449_eq entries0450_eq entries0451_eq entries0452_eq
      model0450
  · exact modelTest_of (by decide) entries0450_eq entries0451_eq entries0452_eq entries0453_eq
      model0451

end NavierStokes.Nonuniqueness.Exact.November.Strain
