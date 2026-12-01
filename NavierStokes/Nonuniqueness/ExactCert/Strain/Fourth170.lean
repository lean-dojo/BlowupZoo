/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries169
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries170
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries171
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth162

/-!
# The rows 1360 to 1367 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1360` to `1367` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1360` to `fourth1367` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth170_spec` (one example): `fourthTest j` passes for the rows `1360` to `1367`.

## Relations

The tests are `fourthInner` of `Strain/FourthNodes.lean`, and the stored numbers are those of
the `Entries` modules. `FourthRows.lean` joins the rows.

## What stays open

Nothing beyond the tests.

Written by `Computation/Exact/generate-strain-inner.py`; do not edit.
-/

@[expose] public section

-- The kernel checks the declarations one after the other, so that it releases its work on a row
-- before the next row.
set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November.Strain

/-- The tests of the fourth differences of the row `1360` pass on the stored numbers of the
rows `1358`, `1359`, `1360`, `1361`, `1362`. -/
theorem fourth1360 :
    fourthInner entries1358 entries1359 entries1360 entries1361 entries1362 = true := by
  cega

/-- The tests of the fourth differences of the row `1361` pass on the stored numbers of the
rows `1359`, `1360`, `1361`, `1362`, `1363`. -/
theorem fourth1361 :
    fourthInner entries1359 entries1360 entries1361 entries1362 entries1363 = true := by
  cega

/-- The tests of the fourth differences of the row `1362` pass on the stored numbers of the
rows `1360`, `1361`, `1362`, `1363`, `1364`. -/
theorem fourth1362 :
    fourthInner entries1360 entries1361 entries1362 entries1363 entries1364 = true := by
  cega

/-- The tests of the fourth differences of the row `1363` pass on the stored numbers of the
rows `1361`, `1362`, `1363`, `1364`, `1365`. -/
theorem fourth1363 :
    fourthInner entries1361 entries1362 entries1363 entries1364 entries1365 = true := by
  cega

/-- The tests of the fourth differences of the row `1364` pass on the stored numbers of the
rows `1362`, `1363`, `1364`, `1365`, `1366`. -/
theorem fourth1364 :
    fourthInner entries1362 entries1363 entries1364 entries1365 entries1366 = true := by
  cega

/-- The tests of the fourth differences of the row `1365` pass on the stored numbers of the
rows `1363`, `1364`, `1365`, `1366`, `1367`. -/
theorem fourth1365 :
    fourthInner entries1363 entries1364 entries1365 entries1366 entries1367 = true := by
  cega

/-- The tests of the fourth differences of the row `1366` pass on the stored numbers of the
rows `1364`, `1365`, `1366`, `1367`, `1368`. -/
theorem fourth1366 :
    fourthInner entries1364 entries1365 entries1366 entries1367 entries1368 = true := by
  cega

/-- The tests of the fourth differences of the row `1367` pass on the stored numbers of the
rows `1365`, `1366`, `1367`, `1368`, `1369`. -/
theorem fourth1367 :
    fourthInner entries1365 entries1366 entries1367 entries1368 entries1369 = true := by
  cega

/-- The test `fourthTest j` passes for `1360 ≤ j ≤ 1367`. -/
theorem fourth170_spec (j : ℕ) (ha : 1360 ≤ j) (hb : j ≤ 1367) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1358_eq entries1359_eq entries1360_eq entries1361_eq entries1362_eq
      fourth1360
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1359_eq entries1360_eq entries1361_eq entries1362_eq entries1363_eq
      fourth1361
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1360_eq entries1361_eq entries1362_eq entries1363_eq entries1364_eq
      fourth1362
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1361_eq entries1362_eq entries1363_eq entries1364_eq entries1365_eq
      fourth1363
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1362_eq entries1363_eq entries1364_eq entries1365_eq entries1366_eq
      fourth1364
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1363_eq entries1364_eq entries1365_eq entries1366_eq entries1367_eq
      fourth1365
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1364_eq entries1365_eq entries1366_eq entries1367_eq entries1368_eq
      fourth1366
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1365_eq entries1366_eq entries1367_eq entries1368_eq entries1369_eq
      fourth1367

end NavierStokes.Nonuniqueness.Exact.November.Strain
