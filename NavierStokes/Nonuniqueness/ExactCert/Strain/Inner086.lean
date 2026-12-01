/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries042
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries043
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner074

/-!
# The rows 344 to 347 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `344` to `347` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0344` to `model0347` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner086_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `344` to `347`.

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

/-- The tests of the row `344` of cells pass on the stored numbers of the rows `343`,
`344`, `345`, `346`. -/
theorem model0344 :
    modelTest 344 0 1410 entries0343 entries0344 entries0345 entries0346 = true := by
  cega

/-- The tests of the row `345` of cells pass on the stored numbers of the rows `344`,
`345`, `346`, `347`. -/
theorem model0345 :
    modelTest 345 0 1410 entries0344 entries0345 entries0346 entries0347 = true := by
  cega

/-- The tests of the row `346` of cells pass on the stored numbers of the rows `345`,
`346`, `347`, `348`. -/
theorem model0346 :
    modelTest 346 0 1410 entries0345 entries0346 entries0347 entries0348 = true := by
  cega

/-- The tests of the row `347` of cells pass on the stored numbers of the rows `346`,
`347`, `348`, `349`. -/
theorem model0347 :
    modelTest 347 0 1410 entries0346 entries0347 entries0348 entries0349 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `344 ≤ j ≤ 347`. -/
theorem inner086_spec (j : ℕ) (ha : 344 ≤ j) (hb : j ≤ 347) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0343_eq entries0344_eq entries0345_eq entries0346_eq
      model0344
  · exact modelTest_of (by decide) entries0344_eq entries0345_eq entries0346_eq entries0347_eq
      model0345
  · exact modelTest_of (by decide) entries0345_eq entries0346_eq entries0347_eq entries0348_eq
      model0346
  · exact modelTest_of (by decide) entries0346_eq entries0347_eq entries0348_eq entries0349_eq
      model0347

end NavierStokes.Nonuniqueness.Exact.November.Strain
