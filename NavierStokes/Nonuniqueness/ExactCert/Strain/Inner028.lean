/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries013
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries014
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner016

/-!
# The rows 112 to 115 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `112` to `115` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0112` to `model0115` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner028_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `112` to `115`.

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

/-- The tests of the row `112` of cells pass on the stored numbers of the rows `111`,
`112`, `113`, `114`. -/
theorem model0112 :
    modelTest 112 0 1410 entries0111 entries0112 entries0113 entries0114 = true := by
  cega

/-- The tests of the row `113` of cells pass on the stored numbers of the rows `112`,
`113`, `114`, `115`. -/
theorem model0113 :
    modelTest 113 0 1410 entries0112 entries0113 entries0114 entries0115 = true := by
  cega

/-- The tests of the row `114` of cells pass on the stored numbers of the rows `113`,
`114`, `115`, `116`. -/
theorem model0114 :
    modelTest 114 0 1410 entries0113 entries0114 entries0115 entries0116 = true := by
  cega

/-- The tests of the row `115` of cells pass on the stored numbers of the rows `114`,
`115`, `116`, `117`. -/
theorem model0115 :
    modelTest 115 0 1410 entries0114 entries0115 entries0116 entries0117 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `112 ≤ j ≤ 115`. -/
theorem inner028_spec (j : ℕ) (ha : 112 ≤ j) (hb : j ≤ 115) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0111_eq entries0112_eq entries0113_eq entries0114_eq
      model0112
  · exact modelTest_of (by decide) entries0112_eq entries0113_eq entries0114_eq entries0115_eq
      model0113
  · exact modelTest_of (by decide) entries0113_eq entries0114_eq entries0115_eq entries0116_eq
      model0114
  · exact modelTest_of (by decide) entries0114_eq entries0115_eq entries0116_eq entries0117_eq
      model0115

end NavierStokes.Nonuniqueness.Exact.November.Strain
