/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries110
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries111
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries112
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests103

/-!
# The rows 888 to 895 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `888` to `895` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. On all of the 8 rows it also runs Sylvester's criterion at every node. The neighbour of the
first row and of the last row of the mesh is the reflected row. Each row has its own theorem, so the
kernel frees its work after every row. The module imports the `Tests` module 8 places before it only
to be built after it, so that a build runs at most 8 modules of tests at a time.

## Main results

* `test0888` to `test0895` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests111_spec` (one example): `rowTest j` passes for the rows `888` to `895`.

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

/-- The test of the row `888` passes on the stored numbers of the rows `887`, `888`, `889`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0888 : outerTest entries0887 entries0888 entries0889 = true := by
  cega

/-- The test of the row `889` passes on the stored numbers of the rows `888`, `889`, `890`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0889 : outerTest entries0888 entries0889 entries0890 = true := by
  cega

/-- The test of the row `890` passes on the stored numbers of the rows `889`, `890`, `891`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0890 : outerTest entries0889 entries0890 entries0891 = true := by
  cega

/-- The test of the row `891` passes on the stored numbers of the rows `890`, `891`, `892`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0891 : outerTest entries0890 entries0891 entries0892 = true := by
  cega

/-- The test of the row `892` passes on the stored numbers of the rows `891`, `892`, `893`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0892 : outerTest entries0891 entries0892 entries0893 = true := by
  cega

/-- The test of the row `893` passes on the stored numbers of the rows `892`, `893`, `894`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0893 : outerTest entries0892 entries0893 entries0894 = true := by
  cega

/-- The test of the row `894` passes on the stored numbers of the rows `893`, `894`, `895`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0894 : outerTest entries0893 entries0894 entries0895 = true := by
  cega

/-- The test of the row `895` passes on the stored numbers of the rows `894`, `895`, `896`:
the guard, the second differences and Sylvester's criterion. -/
theorem test0895 : outerTest entries0894 entries0895 entries0896 = true := by
  cega

/-- The test `rowTest j` passes for `888 ≤ j ≤ 895`. -/
theorem tests111_spec (j : ℕ) (ha : 888 ≤ j) (hb : j ≤ 895) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0887_eq
      entries0888_eq entries0889_eq test0888
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0888_eq
      entries0889_eq entries0890_eq test0889
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0889_eq
      entries0890_eq entries0891_eq test0890
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0890_eq
      entries0891_eq entries0892_eq test0891
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0891_eq
      entries0892_eq entries0893_eq test0892
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0892_eq
      entries0893_eq entries0894_eq test0893
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0893_eq
      entries0894_eq entries0895_eq test0894
  · exact rowTest_of_outer (by decide) (by decide) (by decide) entries0894_eq
      entries0895_eq entries0896_eq test0895

end NavierStokes.Nonuniqueness.Exact.November.Strain
