/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries102
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries103
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner193

/-!
# The rows 820 to 823 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `820` to `823` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0820` to `model0823` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner205_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `820` to `823`.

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

/-- The tests of the row `820` of cells pass on the stored numbers of the rows `819`,
`820`, `821`, `822`. -/
theorem model0820 :
    modelTest 820 0 1410 entries0819 entries0820 entries0821 entries0822 = true := by
  cega

/-- The tests of the row `821` of cells pass on the stored numbers of the rows `820`,
`821`, `822`, `823`. -/
theorem model0821 :
    modelTest 821 0 1410 entries0820 entries0821 entries0822 entries0823 = true := by
  cega

/-- The tests of the row `822` of cells pass on the stored numbers of the rows `821`,
`822`, `823`, `824`. -/
theorem model0822 :
    modelTest 822 0 1410 entries0821 entries0822 entries0823 entries0824 = true := by
  cega

/-- The tests of the row `823` of cells pass on the stored numbers of the rows `822`,
`823`, `824`, `825`. -/
theorem model0823 :
    modelTest 823 0 1410 entries0822 entries0823 entries0824 entries0825 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `820 ≤ j ≤ 823`. -/
theorem inner205_spec (j : ℕ) (ha : 820 ≤ j) (hb : j ≤ 823) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0819_eq entries0820_eq entries0821_eq entries0822_eq
      model0820
  · exact modelTest_of (by decide) entries0820_eq entries0821_eq entries0822_eq entries0823_eq
      model0821
  · exact modelTest_of (by decide) entries0821_eq entries0822_eq entries0823_eq entries0824_eq
      model0822
  · exact modelTest_of (by decide) entries0822_eq entries0823_eq entries0824_eq entries0825_eq
      model0823

end NavierStokes.Nonuniqueness.Exact.November.Strain
