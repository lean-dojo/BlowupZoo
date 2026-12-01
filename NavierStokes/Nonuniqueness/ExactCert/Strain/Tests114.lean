/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries113
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries114
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries115
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests106

/-!
# The rows 912 to 919 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `912` to `919` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test0912` to `test0919` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests114_spec` (one example): `rowTest j` passes for the rows `912` to `919`.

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

/-- The test of the row `912` passes on the stored numbers of the rows `911`, `912`, `913`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0912 : outerTest entries0911 entries0912 entries0913 = true := by
  cega

/-- The test of the row `913` passes on the stored numbers of the rows `912`, `913`, `914`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0913 : outerTest entries0912 entries0913 entries0914 = true := by
  cega

/-- The test of the row `914` passes on the stored numbers of the rows `913`, `914`, `915`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0914 : outerTest entries0913 entries0914 entries0915 = true := by
  cega

/-- The test of the row `915` passes on the stored numbers of the rows `914`, `915`, `916`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0915 : outerTest entries0914 entries0915 entries0916 = true := by
  cega

/-- The test of the row `916` passes on the stored numbers of the rows `915`, `916`, `917`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0916 : outerTest entries0915 entries0916 entries0917 = true := by
  cega

/-- The test of the row `917` passes on the stored numbers of the rows `916`, `917`, `918`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0917 : outerTest entries0916 entries0917 entries0918 = true := by
  cega

/-- The test of the row `918` passes on the stored numbers of the rows `917`, `918`, `919`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0918 : outerTest entries0917 entries0918 entries0919 = true := by
  cega

/-- The test of the row `919` passes on the stored numbers of the rows `918`, `919`, `920`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0919 : outerTest entries0918 entries0919 entries0920 = true := by
  cega

/-- The test `rowTest j` passes for `912 ≤ j ≤ 919`. -/
theorem tests114_spec (j : ℕ) (ha : 912 ≤ j) (hb : j ≤ 919) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0911_eq
      entries0912_eq entries0913_eq test0912
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0912_eq
      entries0913_eq entries0914_eq test0913
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0913_eq
      entries0914_eq entries0915_eq test0914
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0914_eq
      entries0915_eq entries0916_eq test0915
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0915_eq
      entries0916_eq entries0917_eq test0916
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0916_eq
      entries0917_eq entries0918_eq test0917
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0917_eq
      entries0918_eq entries0919_eq test0918
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0918_eq
      entries0919_eq entries0920_eq test0919

end NavierStokes.Nonuniqueness.Exact.November.Strain
