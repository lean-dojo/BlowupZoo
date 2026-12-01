/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries041
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries042
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner071

/-!
# The rows 332 to 335 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `332` to `335` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0332` to `model0335` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner083_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `332` to `335`.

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

/-- The tests of the row `332` of cells pass on the stored numbers of the rows `331`,
`332`, `333`, `334`. -/
theorem model0332 :
    modelTest 332 0 1410 entries0331 entries0332 entries0333 entries0334 = true := by
  cega

/-- The tests of the row `333` of cells pass on the stored numbers of the rows `332`,
`333`, `334`, `335`. -/
theorem model0333 :
    modelTest 333 0 1410 entries0332 entries0333 entries0334 entries0335 = true := by
  cega

/-- The tests of the row `334` of cells pass on the stored numbers of the rows `333`,
`334`, `335`, `336`. -/
theorem model0334 :
    modelTest 334 0 1410 entries0333 entries0334 entries0335 entries0336 = true := by
  cega

/-- The tests of the row `335` of cells pass on the stored numbers of the rows `334`,
`335`, `336`, `337`. -/
theorem model0335 :
    modelTest 335 0 1410 entries0334 entries0335 entries0336 entries0337 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `332 ≤ j ≤ 335`. -/
theorem inner083_spec (j : ℕ) (ha : 332 ≤ j) (hb : j ≤ 335) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0331_eq entries0332_eq entries0333_eq entries0334_eq
      model0332
  · exact modelTest_of (by decide) entries0332_eq entries0333_eq entries0334_eq entries0335_eq
      model0333
  · exact modelTest_of (by decide) entries0333_eq entries0334_eq entries0335_eq entries0336_eq
      model0334
  · exact modelTest_of (by decide) entries0334_eq entries0335_eq entries0336_eq entries0337_eq
      model0335

end NavierStokes.Nonuniqueness.Exact.November.Strain
