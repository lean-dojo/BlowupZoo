/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries012
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries013
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Inner014

/-!
# The rows 104 to 107 of cells: the tests of (4.71) inside the ball

## Motivation

Do the tests of the bound (4.71) inside the ball pass on the rows `104` to `107` of cells of the
mesh `β_j = j π / 2820`?

## The idea

For each row of cells the kernel reads the stored numbers of the two rows of the mesh that bound it
and of the rows below and above, forms the model of every cell, and tests it with the compensation
matrix at the nodes of the mesh of that matrix near the cell, and it runs the tests of the cells.
Each row has its own theorem, so the kernel frees its work after every row. The module imports the
`Inner` module 12 places before it only to be built after it, so that a build runs at most 12 of
these modules at a time.

## Main results

* `model0104` to `model0107` (one example, the November data): the tests of each row pass
  on the stored numbers.
* `inner026_spec` (one example): `modelTest j 0 1410` passes on the rows of the mesh for the rows
  `104` to `107`.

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

/-- The tests of the row `104` of cells pass on the stored numbers of the rows `103`,
`104`, `105`, `106`. -/
theorem model0104 :
    modelTest 104 0 1410 entries0103 entries0104 entries0105 entries0106 = true := by
  cega

/-- The tests of the row `105` of cells pass on the stored numbers of the rows `104`,
`105`, `106`, `107`. -/
theorem model0105 :
    modelTest 105 0 1410 entries0104 entries0105 entries0106 entries0107 = true := by
  cega

/-- The tests of the row `106` of cells pass on the stored numbers of the rows `105`,
`106`, `107`, `108`. -/
theorem model0106 :
    modelTest 106 0 1410 entries0105 entries0106 entries0107 entries0108 = true := by
  cega

/-- The tests of the row `107` of cells pass on the stored numbers of the rows `106`,
`107`, `108`, `109`. -/
theorem model0107 :
    modelTest 107 0 1410 entries0106 entries0107 entries0108 entries0109 = true := by
  cega

/-- The test `modelTest j 0 1410` passes on the rows of the mesh for `104 ≤ j ≤ 107`. -/
theorem inner026_spec (j : ℕ) (ha : 104 ≤ j) (hb : j ≤ 107) :
    modelTest j 0 1410 (rowPack (prevRow j)) (rowPack j) (rowPack (j + 1)) (rowPack (j + 2)) =
      true := by
  interval_cases j
  · exact modelTest_of (by decide) entries0103_eq entries0104_eq entries0105_eq entries0106_eq
      model0104
  · exact modelTest_of (by decide) entries0104_eq entries0105_eq entries0106_eq entries0107_eq
      model0105
  · exact modelTest_of (by decide) entries0105_eq entries0106_eq entries0107_eq entries0108_eq
      model0106
  · exact modelTest_of (by decide) entries0106_eq entries0107_eq entries0108_eq entries0109_eq
      model0107

end NavierStokes.Nonuniqueness.Exact.November.Strain
