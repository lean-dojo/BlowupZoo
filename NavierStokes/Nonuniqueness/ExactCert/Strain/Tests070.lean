/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries069
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries070
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries071
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests062

/-!
# The rows 560 to 567 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `560` to `567` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0560` to `test0567` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests070_spec` (one example): `rowTest j` passes for the rows `560` to `567`.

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

/-- The test of the row `560` passes on the stored numbers of the rows `559`, `560`, `561`:
the guard and the second differences. -/
theorem test0560 : innerTest entries0559 entries0560 entries0561 = true := by
  cega

/-- The test of the row `561` passes on the stored numbers of the rows `560`, `561`, `562`:
the guard and the second differences. -/
theorem test0561 : innerTest entries0560 entries0561 entries0562 = true := by
  cega

/-- The test of the row `562` passes on the stored numbers of the rows `561`, `562`, `563`:
the guard and the second differences. -/
theorem test0562 : innerTest entries0561 entries0562 entries0563 = true := by
  cega

/-- The test of the row `563` passes on the stored numbers of the rows `562`, `563`, `564`:
the guard and the second differences. -/
theorem test0563 : innerTest entries0562 entries0563 entries0564 = true := by
  cega

/-- The test of the row `564` passes on the stored numbers of the rows `563`, `564`, `565`:
the guard and the second differences. -/
theorem test0564 : innerTest entries0563 entries0564 entries0565 = true := by
  cega

/-- The test of the row `565` passes on the stored numbers of the rows `564`, `565`, `566`:
the guard and the second differences. -/
theorem test0565 : innerTest entries0564 entries0565 entries0566 = true := by
  cega

/-- The test of the row `566` passes on the stored numbers of the rows `565`, `566`, `567`:
the guard and the second differences. -/
theorem test0566 : innerTest entries0565 entries0566 entries0567 = true := by
  cega

/-- The test of the row `567` passes on the stored numbers of the rows `566`, `567`, `568`:
the guard and the second differences. -/
theorem test0567 : innerTest entries0566 entries0567 entries0568 = true := by
  cega

/-- The test `rowTest j` passes for `560 ≤ j ≤ 567`. -/
theorem tests070_spec (j : ℕ) (ha : 560 ≤ j) (hb : j ≤ 567) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0559_eq
      entries0560_eq entries0561_eq test0560
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0560_eq
      entries0561_eq entries0562_eq test0561
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0561_eq
      entries0562_eq entries0563_eq test0562
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0562_eq
      entries0563_eq entries0564_eq test0563
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0563_eq
      entries0564_eq entries0565_eq test0564
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0564_eq
      entries0565_eq entries0566_eq test0565
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0565_eq
      entries0566_eq entries0567_eq test0566
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0566_eq
      entries0567_eq entries0568_eq test0567

end NavierStokes.Nonuniqueness.Exact.November.Strain
