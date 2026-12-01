/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries001
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries002
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes

/-!
# The rows 12 to 15 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `12` to `15` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row.

## Main results

* `model0012` to `model0015` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner003_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `12` to `15`.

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

/-- The tests of the row `12` of cells pass on the stored numbers of the rows `11`,
`12`, `13`, `14`. -/
theorem model0012 :
    modelTest 12 0 1410 entries0011 entries0012 entries0013 entries0014 = true := by
  cega

/-- The tests of the row `13` of cells pass on the stored numbers of the rows `12`,
`13`, `14`, `15`. -/
theorem model0013 :
    modelTest 13 0 1410 entries0012 entries0013 entries0014 entries0015 = true := by
  cega

/-- The tests of the row `14` of cells pass on the stored numbers of the rows `13`,
`14`, `15`, `16`. -/
theorem model0014 :
    modelTest 14 0 1410 entries0013 entries0014 entries0015 entries0016 = true := by
  cega

/-- The tests of the row `15` of cells pass on the stored numbers of the rows `14`,
`15`, `16`, `17`. -/
theorem model0015 :
    modelTest 15 0 1410 entries0014 entries0015 entries0016 entries0017 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `12 ≤ j ≤ 15`. -/
theorem inner003_spec (j : ℕ) (ha : 12 ≤ j) (hb : j ≤ 15) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0011_eq entries0012_eq entries0013_eq entries0014_eq
      model0012
  · exact modelTest_of (by decide) entries0012_eq entries0013_eq entries0014_eq entries0015_eq
      model0013
  · exact modelTest_of (by decide) entries0013_eq entries0014_eq entries0015_eq entries0016_eq
      model0014
  · exact modelTest_of (by decide) entries0014_eq entries0015_eq entries0016_eq entries0017_eq
      model0015

end NavierStokes.Nonuniqueness.Exact.November.Strain
