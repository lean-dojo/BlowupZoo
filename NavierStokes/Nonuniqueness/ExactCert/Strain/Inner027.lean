/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries013
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries014
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner015

/-!
# The rows 108 to 111 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `108` to `111` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0108` to `model0111` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner027_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `108` to `111`.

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

/-- The tests of the row `108` of cells pass on the stored numbers of the rows `107`,
`108`, `109`, `110`. -/
theorem model0108 :
    modelTest 108 0 1410 entries0107 entries0108 entries0109 entries0110 = true := by
  cega

/-- The tests of the row `109` of cells pass on the stored numbers of the rows `108`,
`109`, `110`, `111`. -/
theorem model0109 :
    modelTest 109 0 1410 entries0108 entries0109 entries0110 entries0111 = true := by
  cega

/-- The tests of the row `110` of cells pass on the stored numbers of the rows `109`,
`110`, `111`, `112`. -/
theorem model0110 :
    modelTest 110 0 1410 entries0109 entries0110 entries0111 entries0112 = true := by
  cega

/-- The tests of the row `111` of cells pass on the stored numbers of the rows `110`,
`111`, `112`, `113`. -/
theorem model0111 :
    modelTest 111 0 1410 entries0110 entries0111 entries0112 entries0113 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `108 ≤ j ≤ 111`. -/
theorem inner027_spec (j : ℕ) (ha : 108 ≤ j) (hb : j ≤ 111) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0107_eq entries0108_eq entries0109_eq entries0110_eq
      model0108
  · exact modelTest_of (by decide) entries0108_eq entries0109_eq entries0110_eq entries0111_eq
      model0109
  · exact modelTest_of (by decide) entries0109_eq entries0110_eq entries0111_eq entries0112_eq
      model0110
  · exact modelTest_of (by decide) entries0110_eq entries0111_eq entries0112_eq entries0113_eq
      model0111

end NavierStokes.Nonuniqueness.Exact.November.Strain
