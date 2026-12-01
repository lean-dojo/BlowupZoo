/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries007
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries008
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner004

/-!
# The rows 64 to 67 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `64` to `67` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0064` to `model0067` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner016_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `64` to `67`.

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

/-- The tests of the row `64` of cells pass on the stored numbers of the rows `63`,
`64`, `65`, `66`. -/
theorem model0064 :
    modelTest 64 0 1410 entries0063 entries0064 entries0065 entries0066 = true := by
  cega

/-- The tests of the row `65` of cells pass on the stored numbers of the rows `64`,
`65`, `66`, `67`. -/
theorem model0065 :
    modelTest 65 0 1410 entries0064 entries0065 entries0066 entries0067 = true := by
  cega

/-- The tests of the row `66` of cells pass on the stored numbers of the rows `65`,
`66`, `67`, `68`. -/
theorem model0066 :
    modelTest 66 0 1410 entries0065 entries0066 entries0067 entries0068 = true := by
  cega

/-- The tests of the row `67` of cells pass on the stored numbers of the rows `66`,
`67`, `68`, `69`. -/
theorem model0067 :
    modelTest 67 0 1410 entries0066 entries0067 entries0068 entries0069 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `64 ≤ j ≤ 67`. -/
theorem inner016_spec (j : ℕ) (ha : 64 ≤ j) (hb : j ≤ 67) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0063_eq entries0064_eq entries0065_eq entries0066_eq
      model0064
  · exact modelTest_of (by decide) entries0064_eq entries0065_eq entries0066_eq entries0067_eq
      model0065
  · exact modelTest_of (by decide) entries0065_eq entries0066_eq entries0067_eq entries0068_eq
      model0066
  · exact modelTest_of (by decide) entries0066_eq entries0067_eq entries0068_eq entries0069_eq
      model0067

end NavierStokes.Nonuniqueness.Exact.November.Strain
