/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries082
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries083
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner154

/-!
# The rows 664 to 667 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `664` to `667` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0664` to `model0667` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner166_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `664` to `667`.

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

/-- The tests of the row `664` of cells pass on the stored numbers of the rows `663`,
`664`, `665`, `666`. -/
theorem model0664 :
    modelTest 664 0 1410 entries0663 entries0664 entries0665 entries0666 = true := by
  cega

/-- The tests of the row `665` of cells pass on the stored numbers of the rows `664`,
`665`, `666`, `667`. -/
theorem model0665 :
    modelTest 665 0 1410 entries0664 entries0665 entries0666 entries0667 = true := by
  cega

/-- The tests of the row `666` of cells pass on the stored numbers of the rows `665`,
`666`, `667`, `668`. -/
theorem model0666 :
    modelTest 666 0 1410 entries0665 entries0666 entries0667 entries0668 = true := by
  cega

/-- The tests of the row `667` of cells pass on the stored numbers of the rows `666`,
`667`, `668`, `669`. -/
theorem model0667 :
    modelTest 667 0 1410 entries0666 entries0667 entries0668 entries0669 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `664 ≤ j ≤ 667`. -/
theorem inner166_spec (j : ℕ) (ha : 664 ≤ j) (hb : j ≤ 667) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0663_eq entries0664_eq entries0665_eq entries0666_eq
      model0664
  · exact modelTest_of (by decide) entries0664_eq entries0665_eq entries0666_eq entries0667_eq
      model0665
  · exact modelTest_of (by decide) entries0665_eq entries0666_eq entries0667_eq entries0668_eq
      model0666
  · exact modelTest_of (by decide) entries0666_eq entries0667_eq entries0668_eq entries0669_eq
      model0667

end NavierStokes.Nonuniqueness.Exact.November.Strain
