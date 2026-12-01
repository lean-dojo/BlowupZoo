/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries056
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries057
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries058
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests049

/-!
# The rows 456 to 463 of the mesh: the tests of the frame matrix of `∇Ū`

## Motivation

Do the tests of the outer bound of (4.71) pass at the rows `456` to `463` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row and of its two neighbours, checks the guard of the row
and compares the second differences of the six entries across the rows and along the row with their
bounds. The neighbour of the first row and of the last row of the mesh is the reflected row. Each
row has its own theorem, so the kernel frees its work after every row. The module imports the
`Tests` module 8 places before it only to be built after it, so that a build runs at most 8 modules
of tests at a time.

## Main results

* `test0456` to `test0463` (one example, the November profile): the test of each row passes on the
  stored numbers.
* `tests057_spec` (one example): `rowTest j` passes for the rows `456` to `463`.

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

/-- The test of the row `456` passes on the stored numbers of the rows `455`, `456`, `457`:
the guard and the second differences. -/
theorem test0456 : innerTest entries0455 entries0456 entries0457 = true := by
  cega

/-- The test of the row `457` passes on the stored numbers of the rows `456`, `457`, `458`:
the guard and the second differences. -/
theorem test0457 : innerTest entries0456 entries0457 entries0458 = true := by
  cega

/-- The test of the row `458` passes on the stored numbers of the rows `457`, `458`, `459`:
the guard and the second differences. -/
theorem test0458 : innerTest entries0457 entries0458 entries0459 = true := by
  cega

/-- The test of the row `459` passes on the stored numbers of the rows `458`, `459`, `460`:
the guard and the second differences. -/
theorem test0459 : innerTest entries0458 entries0459 entries0460 = true := by
  cega

/-- The test of the row `460` passes on the stored numbers of the rows `459`, `460`, `461`:
the guard and the second differences. -/
theorem test0460 : innerTest entries0459 entries0460 entries0461 = true := by
  cega

/-- The test of the row `461` passes on the stored numbers of the rows `460`, `461`, `462`:
the guard and the second differences. -/
theorem test0461 : innerTest entries0460 entries0461 entries0462 = true := by
  cega

/-- The test of the row `462` passes on the stored numbers of the rows `461`, `462`, `463`:
the guard and the second differences. -/
theorem test0462 : innerTest entries0461 entries0462 entries0463 = true := by
  cega

/-- The test of the row `463` passes on the stored numbers of the rows `462`, `463`, `464`:
the guard and the second differences. -/
theorem test0463 : innerTest entries0462 entries0463 entries0464 = true := by
  cega

/-- The test `rowTest j` passes for `456 ≤ j ≤ 463`. -/
theorem tests057_spec (j : ℕ) (ha : 456 ≤ j) (hb : j ≤ 463) : rowTest j = true := by
  interval_cases j
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0455_eq
      entries0456_eq entries0457_eq test0456
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0456_eq
      entries0457_eq entries0458_eq test0457
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0457_eq
      entries0458_eq entries0459_eq test0458
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0458_eq
      entries0459_eq entries0460_eq test0459
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0459_eq
      entries0460_eq entries0461_eq test0460
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0460_eq
      entries0461_eq entries0462_eq test0461
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0461_eq
      entries0462_eq entries0463_eq test0462
  · exact rowTest_of_inner (by decide) (by decide) (by decide) entries0462_eq
      entries0463_eq entries0464_eq test0463

end NavierStokes.Nonuniqueness.Exact.November.Strain
