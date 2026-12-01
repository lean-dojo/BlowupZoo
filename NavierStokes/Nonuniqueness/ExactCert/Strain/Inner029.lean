/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries014
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries015
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner017

/-!
# The rows 116 to 119 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `116` to `119` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0116` to `model0119` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner029_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `116` to `119`.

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

/-- The tests of the row `116` of cells pass on the stored numbers of the rows `115`,
`116`, `117`, `118`. -/
theorem model0116 :
    modelTest 116 0 1410 entries0115 entries0116 entries0117 entries0118 = true := by
  cega

/-- The tests of the row `117` of cells pass on the stored numbers of the rows `116`,
`117`, `118`, `119`. -/
theorem model0117 :
    modelTest 117 0 1410 entries0116 entries0117 entries0118 entries0119 = true := by
  cega

/-- The tests of the row `118` of cells pass on the stored numbers of the rows `117`,
`118`, `119`, `120`. -/
theorem model0118 :
    modelTest 118 0 1410 entries0117 entries0118 entries0119 entries0120 = true := by
  cega

/-- The tests of the row `119` of cells pass on the stored numbers of the rows `118`,
`119`, `120`, `121`. -/
theorem model0119 :
    modelTest 119 0 1410 entries0118 entries0119 entries0120 entries0121 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `116 ≤ j ≤ 119`. -/
theorem inner029_spec (j : ℕ) (ha : 116 ≤ j) (hb : j ≤ 119) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0115_eq entries0116_eq entries0117_eq entries0118_eq
      model0116
  · exact modelTest_of (by decide) entries0116_eq entries0117_eq entries0118_eq entries0119_eq
      model0117
  · exact modelTest_of (by decide) entries0117_eq entries0118_eq entries0119_eq entries0120_eq
      model0118
  · exact modelTest_of (by decide) entries0118_eq entries0119_eq entries0120_eq entries0121_eq
      model0119

end NavierStokes.Nonuniqueness.Exact.November.Strain
