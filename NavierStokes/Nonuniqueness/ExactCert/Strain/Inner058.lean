/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries028
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries029
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner046

/-!
# The rows 232 to 235 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `232` to `235` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0232` to `model0235` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner058_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `232` to `235`.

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

/-- The tests of the row `232` of cells pass on the stored numbers of the rows `231`,
`232`, `233`, `234`. -/
theorem model0232 :
    modelTest 232 0 1410 entries0231 entries0232 entries0233 entries0234 = true := by
  cega

/-- The tests of the row `233` of cells pass on the stored numbers of the rows `232`,
`233`, `234`, `235`. -/
theorem model0233 :
    modelTest 233 0 1410 entries0232 entries0233 entries0234 entries0235 = true := by
  cega

/-- The tests of the row `234` of cells pass on the stored numbers of the rows `233`,
`234`, `235`, `236`. -/
theorem model0234 :
    modelTest 234 0 1410 entries0233 entries0234 entries0235 entries0236 = true := by
  cega

/-- The tests of the row `235` of cells pass on the stored numbers of the rows `234`,
`235`, `236`, `237`. -/
theorem model0235 :
    modelTest 235 0 1410 entries0234 entries0235 entries0236 entries0237 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `232 ≤ j ≤ 235`. -/
theorem inner058_spec (j : ℕ) (ha : 232 ≤ j) (hb : j ≤ 235) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0231_eq entries0232_eq entries0233_eq entries0234_eq
      model0232
  · exact modelTest_of (by decide) entries0232_eq entries0233_eq entries0234_eq entries0235_eq
      model0233
  · exact modelTest_of (by decide) entries0233_eq entries0234_eq entries0235_eq entries0236_eq
      model0234
  · exact modelTest_of (by decide) entries0234_eq entries0235_eq entries0236_eq entries0237_eq
      model0235

end NavierStokes.Nonuniqueness.Exact.November.Strain
