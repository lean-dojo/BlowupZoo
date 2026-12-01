/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries057
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries058
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner103

/-!
# The rows 460 to 463 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `460` to `463` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0460` to `model0463` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner115_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `460` to `463`.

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

/-- The tests of the row `460` of cells pass on the stored numbers of the rows `459`,
`460`, `461`, `462`. -/
theorem model0460 :
    modelTest 460 0 1410 entries0459 entries0460 entries0461 entries0462 = true := by
  cega

/-- The tests of the row `461` of cells pass on the stored numbers of the rows `460`,
`461`, `462`, `463`. -/
theorem model0461 :
    modelTest 461 0 1410 entries0460 entries0461 entries0462 entries0463 = true := by
  cega

/-- The tests of the row `462` of cells pass on the stored numbers of the rows `461`,
`462`, `463`, `464`. -/
theorem model0462 :
    modelTest 462 0 1410 entries0461 entries0462 entries0463 entries0464 = true := by
  cega

/-- The tests of the row `463` of cells pass on the stored numbers of the rows `462`,
`463`, `464`, `465`. -/
theorem model0463 :
    modelTest 463 0 1410 entries0462 entries0463 entries0464 entries0465 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `460 ≤ j ≤ 463`. -/
theorem inner115_spec (j : ℕ) (ha : 460 ≤ j) (hb : j ≤ 463) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0459_eq entries0460_eq entries0461_eq entries0462_eq
      model0460
  · exact modelTest_of (by decide) entries0460_eq entries0461_eq entries0462_eq entries0463_eq
      model0461
  · exact modelTest_of (by decide) entries0461_eq entries0462_eq entries0463_eq entries0464_eq
      model0462
  · exact modelTest_of (by decide) entries0462_eq entries0463_eq entries0464_eq entries0465_eq
      model0463

end NavierStokes.Nonuniqueness.Exact.November.Strain
