/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries015
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries016
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner020

/-!
# The rows 128 to 131 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `128` to `131` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0128` to `model0131` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner032_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `128` to `131`.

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

/-- The tests of the row `128` of cells pass on the stored numbers of the rows `127`,
`128`, `129`, `130`. -/
theorem model0128 :
    modelTest 128 0 1410 entries0127 entries0128 entries0129 entries0130 = true := by
  cega

/-- The tests of the row `129` of cells pass on the stored numbers of the rows `128`,
`129`, `130`, `131`. -/
theorem model0129 :
    modelTest 129 0 1410 entries0128 entries0129 entries0130 entries0131 = true := by
  cega

/-- The tests of the row `130` of cells pass on the stored numbers of the rows `129`,
`130`, `131`, `132`. -/
theorem model0130 :
    modelTest 130 0 1410 entries0129 entries0130 entries0131 entries0132 = true := by
  cega

/-- The tests of the row `131` of cells pass on the stored numbers of the rows `130`,
`131`, `132`, `133`. -/
theorem model0131 :
    modelTest 131 0 1410 entries0130 entries0131 entries0132 entries0133 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `128 ≤ j ≤ 131`. -/
theorem inner032_spec (j : ℕ) (ha : 128 ≤ j) (hb : j ≤ 131) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0127_eq entries0128_eq entries0129_eq entries0130_eq
      model0128
  · exact modelTest_of (by decide) entries0128_eq entries0129_eq entries0130_eq entries0131_eq
      model0129
  · exact modelTest_of (by decide) entries0129_eq entries0130_eq entries0131_eq entries0132_eq
      model0130
  · exact modelTest_of (by decide) entries0130_eq entries0131_eq entries0132_eq entries0133_eq
      model0131

end NavierStokes.Nonuniqueness.Exact.November.Strain
