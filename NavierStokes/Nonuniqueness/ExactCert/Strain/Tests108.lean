/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries107
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries108
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries109
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests100

/-!
# The rows 864 to 871 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `864` to `871` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On 3 of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test0864` to `test0871` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests108_spec` (one example): `rowTest j` passes for the rows `864` to `871`.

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

/-- The test of the row `864` passes on the stored numbers of the rows `863`, `864`, `865`:
the guard and the second differences. -/
theorem test0864 : innerTest entries0863 entries0864 entries0865 = true := by
  cega

/-- The test of the row `865` passes on the stored numbers of the rows `864`, `865`, `866`:
the guard and the second differences. -/
theorem test0865 : innerTest entries0864 entries0865 entries0866 = true := by
  cega

/-- The test of the row `866` passes on the stored numbers of the rows `865`, `866`, `867`:
the guard and the second differences. -/
theorem test0866 : innerTest entries0865 entries0866 entries0867 = true := by
  cega

/-- The test of the row `867` passes on the stored numbers of the rows `866`, `867`, `868`:
the guard and the second differences. -/
theorem test0867 : innerTest entries0866 entries0867 entries0868 = true := by
  cega

/-- The test of the row `868` passes on the stored numbers of the rows `867`, `868`, `869`:
the guard and the second differences. -/
theorem test0868 : innerTest entries0867 entries0868 entries0869 = true := by
  cega

/-- The test of the row `869` passes on the stored numbers of the rows `868`, `869`, `870`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0869 : outerTest entries0868 entries0869 entries0870 = true := by
  cega

/-- The test of the row `870` passes on the stored numbers of the rows `869`, `870`, `871`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0870 : outerTest entries0869 entries0870 entries0871 = true := by
  cega

/-- The test of the row `871` passes on the stored numbers of the rows `870`, `871`, `872`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0871 : outerTest entries0870 entries0871 entries0872 = true := by
  cega

/-- The test `rowTest j` passes for `864 ≤ j ≤ 871`. -/
theorem tests108_spec (j : ℕ) (ha : 864 ≤ j) (hb : j ≤ 871) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0863_eq
      entries0864_eq entries0865_eq test0864
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0864_eq
      entries0865_eq entries0866_eq test0865
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0865_eq
      entries0866_eq entries0867_eq test0866
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0866_eq
      entries0867_eq entries0868_eq test0867
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0867_eq
      entries0868_eq entries0869_eq test0868
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0868_eq
      entries0869_eq entries0870_eq test0869
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0869_eq
      entries0870_eq entries0871_eq test0870
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0870_eq
      entries0871_eq entries0872_eq test0871

end NavierStokes.Nonuniqueness.Exact.November.Strain
