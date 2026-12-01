/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries094
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries095
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries096
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests087

/-!
# The rows 760 to 767 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `760` to `767` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0760` to `test0767` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests095_spec` (one example): `rowTest j` passes for the rows `760` to `767`.

## Relations

The tests are `innerTest` and `outerTest` of `Strain/Nodes.lean`, and the stored numbers are
those of the `Entries` modules. `Rows.lean` joins the rows.

## What stays open

Nothing beyond the tests.

Written by `Computation/Exact/generate-strain-rows.py`; do not edit.
-/

@[expose] public section

-- The kernel checks the declarations one after the other, so that it releases its work on a row
-- before the next row.
set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November.Strain

/-- The test of the row `760` passes on the stored numbers of the rows `759`, `760`, `761`:
the guard and the second differences. -/
theorem test0760 : innerTest entries0759 entries0760 entries0761 = true := by
  cega

/-- The test of the row `761` passes on the stored numbers of the rows `760`, `761`, `762`:
the guard and the second differences. -/
theorem test0761 : innerTest entries0760 entries0761 entries0762 = true := by
  cega

/-- The test of the row `762` passes on the stored numbers of the rows `761`, `762`, `763`:
the guard and the second differences. -/
theorem test0762 : innerTest entries0761 entries0762 entries0763 = true := by
  cega

/-- The test of the row `763` passes on the stored numbers of the rows `762`, `763`, `764`:
the guard and the second differences. -/
theorem test0763 : innerTest entries0762 entries0763 entries0764 = true := by
  cega

/-- The test of the row `764` passes on the stored numbers of the rows `763`, `764`, `765`:
the guard and the second differences. -/
theorem test0764 : innerTest entries0763 entries0764 entries0765 = true := by
  cega

/-- The test of the row `765` passes on the stored numbers of the rows `764`, `765`, `766`:
the guard and the second differences. -/
theorem test0765 : innerTest entries0764 entries0765 entries0766 = true := by
  cega

/-- The test of the row `766` passes on the stored numbers of the rows `765`, `766`, `767`:
the guard and the second differences. -/
theorem test0766 : innerTest entries0765 entries0766 entries0767 = true := by
  cega

/-- The test of the row `767` passes on the stored numbers of the rows `766`, `767`, `768`:
the guard and the second differences. -/
theorem test0767 : innerTest entries0766 entries0767 entries0768 = true := by
  cega

/-- The test `rowTest j` passes for `760 ≤ j ≤ 767`. -/
theorem tests095_spec (j : ℕ) (ha : 760 ≤ j) (hb : j ≤ 767) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0759_eq
      entries0760_eq entries0761_eq test0760
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0760_eq
      entries0761_eq entries0762_eq test0761
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0761_eq
      entries0762_eq entries0763_eq test0762
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0762_eq
      entries0763_eq entries0764_eq test0763
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0763_eq
      entries0764_eq entries0765_eq test0764
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0764_eq
      entries0765_eq entries0766_eq test0765
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0765_eq
      entries0766_eq entries0767_eq test0766
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0766_eq
      entries0767_eq entries0768_eq test0767

end NavierStokes.Nonuniqueness.Exact.November.Strain
