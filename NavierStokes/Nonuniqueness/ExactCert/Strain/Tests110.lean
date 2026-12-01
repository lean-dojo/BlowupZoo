/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries109
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries110
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries111
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests102

/-!
# The rows 880 to 887 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `880` to `887` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test0880` to `test0887` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests110_spec` (one example): `rowTest j` passes for the rows `880` to `887`.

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

/-- The test of the row `880` passes on the stored numbers of the rows `879`, `880`, `881`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0880 : outerTest entries0879 entries0880 entries0881 = true := by
  cega

/-- The test of the row `881` passes on the stored numbers of the rows `880`, `881`, `882`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0881 : outerTest entries0880 entries0881 entries0882 = true := by
  cega

/-- The test of the row `882` passes on the stored numbers of the rows `881`, `882`, `883`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0882 : outerTest entries0881 entries0882 entries0883 = true := by
  cega

/-- The test of the row `883` passes on the stored numbers of the rows `882`, `883`, `884`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0883 : outerTest entries0882 entries0883 entries0884 = true := by
  cega

/-- The test of the row `884` passes on the stored numbers of the rows `883`, `884`, `885`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0884 : outerTest entries0883 entries0884 entries0885 = true := by
  cega

/-- The test of the row `885` passes on the stored numbers of the rows `884`, `885`, `886`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0885 : outerTest entries0884 entries0885 entries0886 = true := by
  cega

/-- The test of the row `886` passes on the stored numbers of the rows `885`, `886`, `887`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0886 : outerTest entries0885 entries0886 entries0887 = true := by
  cega

/-- The test of the row `887` passes on the stored numbers of the rows `886`, `887`, `888`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0887 : outerTest entries0886 entries0887 entries0888 = true := by
  cega

/-- The test `rowTest j` passes for `880 ≤ j ≤ 887`. -/
theorem tests110_spec (j : ℕ) (ha : 880 ≤ j) (hb : j ≤ 887) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0879_eq
      entries0880_eq entries0881_eq test0880
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0880_eq
      entries0881_eq entries0882_eq test0881
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0881_eq
      entries0882_eq entries0883_eq test0882
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0882_eq
      entries0883_eq entries0884_eq test0883
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0883_eq
      entries0884_eq entries0885_eq test0884
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0884_eq
      entries0885_eq entries0886_eq test0885
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0885_eq
      entries0886_eq entries0887_eq test0886
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0886_eq
      entries0887_eq entries0888_eq test0887

end NavierStokes.Nonuniqueness.Exact.November.Strain
