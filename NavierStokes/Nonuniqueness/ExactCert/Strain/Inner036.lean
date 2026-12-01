/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries017
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries018
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner024

/-!
# The rows 144 to 147 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `144` to `147` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0144` to `model0147` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner036_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `144` to `147`.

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

/-- The tests of the row `144` of cells pass on the stored numbers of the rows `143`,
`144`, `145`, `146`. -/
theorem model0144 :
    modelTest 144 0 1410 entries0143 entries0144 entries0145 entries0146 = true := by
  cega

/-- The tests of the row `145` of cells pass on the stored numbers of the rows `144`,
`145`, `146`, `147`. -/
theorem model0145 :
    modelTest 145 0 1410 entries0144 entries0145 entries0146 entries0147 = true := by
  cega

/-- The tests of the row `146` of cells pass on the stored numbers of the rows `145`,
`146`, `147`, `148`. -/
theorem model0146 :
    modelTest 146 0 1410 entries0145 entries0146 entries0147 entries0148 = true := by
  cega

/-- The tests of the row `147` of cells pass on the stored numbers of the rows `146`,
`147`, `148`, `149`. -/
theorem model0147 :
    modelTest 147 0 1410 entries0146 entries0147 entries0148 entries0149 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `144 ≤ j ≤ 147`. -/
theorem inner036_spec (j : ℕ) (ha : 144 ≤ j) (hb : j ≤ 147) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0143_eq entries0144_eq entries0145_eq entries0146_eq
      model0144
  · exact modelTest_of (by decide) entries0144_eq entries0145_eq entries0146_eq entries0147_eq
      model0145
  · exact modelTest_of (by decide) entries0145_eq entries0146_eq entries0147_eq entries0148_eq
      model0146
  · exact modelTest_of (by decide) entries0146_eq entries0147_eq entries0148_eq entries0149_eq
      model0147

end NavierStokes.Nonuniqueness.Exact.November.Strain
