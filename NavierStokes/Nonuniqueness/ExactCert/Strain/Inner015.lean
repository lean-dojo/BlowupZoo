/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries007
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries008
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner003

/-!
# The rows 60 to 63 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `60` to `63` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0060` to `model0063` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner015_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `60` to `63`.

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

/-- The tests of the row `60` of cells pass on the stored numbers of the rows `59`,
`60`, `61`, `62`. -/
theorem model0060 :
    modelTest 60 0 1410 entries0059 entries0060 entries0061 entries0062 = true := by
  cega

/-- The tests of the row `61` of cells pass on the stored numbers of the rows `60`,
`61`, `62`, `63`. -/
theorem model0061 :
    modelTest 61 0 1410 entries0060 entries0061 entries0062 entries0063 = true := by
  cega

/-- The tests of the row `62` of cells pass on the stored numbers of the rows `61`,
`62`, `63`, `64`. -/
theorem model0062 :
    modelTest 62 0 1410 entries0061 entries0062 entries0063 entries0064 = true := by
  cega

/-- The tests of the row `63` of cells pass on the stored numbers of the rows `62`,
`63`, `64`, `65`. -/
theorem model0063 :
    modelTest 63 0 1410 entries0062 entries0063 entries0064 entries0065 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `60 ≤ j ≤ 63`. -/
theorem inner015_spec (j : ℕ) (ha : 60 ≤ j) (hb : j ≤ 63) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0059_eq entries0060_eq entries0061_eq entries0062_eq
      model0060
  · exact modelTest_of (by decide) entries0060_eq entries0061_eq entries0062_eq entries0063_eq
      model0061
  · exact modelTest_of (by decide) entries0061_eq entries0062_eq entries0063_eq entries0064_eq
      model0062
  · exact modelTest_of (by decide) entries0062_eq entries0063_eq entries0064_eq entries0065_eq
      model0063

end NavierStokes.Nonuniqueness.Exact.November.Strain
