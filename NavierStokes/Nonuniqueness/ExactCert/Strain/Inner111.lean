/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries055
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries056
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner099

/-!
# The rows 444 to 447 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `444` to `447` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0444` to `model0447` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner111_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `444` to `447`.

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

/-- The tests of the row `444` of cells pass on the stored numbers of the rows `443`,
`444`, `445`, `446`. -/
theorem model0444 :
    modelTest 444 0 1410 entries0443 entries0444 entries0445 entries0446 = true := by
  cega

/-- The tests of the row `445` of cells pass on the stored numbers of the rows `444`,
`445`, `446`, `447`. -/
theorem model0445 :
    modelTest 445 0 1410 entries0444 entries0445 entries0446 entries0447 = true := by
  cega

/-- The tests of the row `446` of cells pass on the stored numbers of the rows `445`,
`446`, `447`, `448`. -/
theorem model0446 :
    modelTest 446 0 1410 entries0445 entries0446 entries0447 entries0448 = true := by
  cega

/-- The tests of the row `447` of cells pass on the stored numbers of the rows `446`,
`447`, `448`, `449`. -/
theorem model0447 :
    modelTest 447 0 1410 entries0446 entries0447 entries0448 entries0449 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `444 ≤ j ≤ 447`. -/
theorem inner111_spec (j : ℕ) (ha : 444 ≤ j) (hb : j ≤ 447) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0443_eq entries0444_eq entries0445_eq entries0446_eq
      model0444
  · exact modelTest_of (by decide) entries0444_eq entries0445_eq entries0446_eq entries0447_eq
      model0445
  · exact modelTest_of (by decide) entries0445_eq entries0446_eq entries0447_eq entries0448_eq
      model0446
  · exact modelTest_of (by decide) entries0446_eq entries0447_eq entries0448_eq entries0449_eq
      model0447

end NavierStokes.Nonuniqueness.Exact.November.Strain
