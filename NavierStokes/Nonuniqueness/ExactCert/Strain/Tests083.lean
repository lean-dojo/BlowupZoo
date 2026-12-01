/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries082
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries083
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries084
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests075

/-!
# The rows 664 to 671 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `664` to `671` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0664` to `test0671` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests083_spec` (one example): `rowTest j` passes for the rows `664` to `671`.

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

/-- The test of the row `664` passes on the stored numbers of the rows `663`, `664`, `665`:
the guard and the second differences. -/
theorem test0664 : innerTest entries0663 entries0664 entries0665 = true := by
  cega

/-- The test of the row `665` passes on the stored numbers of the rows `664`, `665`, `666`:
the guard and the second differences. -/
theorem test0665 : innerTest entries0664 entries0665 entries0666 = true := by
  cega

/-- The test of the row `666` passes on the stored numbers of the rows `665`, `666`, `667`:
the guard and the second differences. -/
theorem test0666 : innerTest entries0665 entries0666 entries0667 = true := by
  cega

/-- The test of the row `667` passes on the stored numbers of the rows `666`, `667`, `668`:
the guard and the second differences. -/
theorem test0667 : innerTest entries0666 entries0667 entries0668 = true := by
  cega

/-- The test of the row `668` passes on the stored numbers of the rows `667`, `668`, `669`:
the guard and the second differences. -/
theorem test0668 : innerTest entries0667 entries0668 entries0669 = true := by
  cega

/-- The test of the row `669` passes on the stored numbers of the rows `668`, `669`, `670`:
the guard and the second differences. -/
theorem test0669 : innerTest entries0668 entries0669 entries0670 = true := by
  cega

/-- The test of the row `670` passes on the stored numbers of the rows `669`, `670`, `671`:
the guard and the second differences. -/
theorem test0670 : innerTest entries0669 entries0670 entries0671 = true := by
  cega

/-- The test of the row `671` passes on the stored numbers of the rows `670`, `671`, `672`:
the guard and the second differences. -/
theorem test0671 : innerTest entries0670 entries0671 entries0672 = true := by
  cega

/-- The test `rowTest j` passes for `664 ≤ j ≤ 671`. -/
theorem tests083_spec (j : ℕ) (ha : 664 ≤ j) (hb : j ≤ 671) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0663_eq
      entries0664_eq entries0665_eq test0664
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0664_eq
      entries0665_eq entries0666_eq test0665
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0665_eq
      entries0666_eq entries0667_eq test0666
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0666_eq
      entries0667_eq entries0668_eq test0667
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0667_eq
      entries0668_eq entries0669_eq test0668
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0668_eq
      entries0669_eq entries0670_eq test0669
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0669_eq
      entries0670_eq entries0671_eq test0670
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0670_eq
      entries0671_eq entries0672_eq test0671

end NavierStokes.Nonuniqueness.Exact.November.Strain
