/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries168
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries169
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries170
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth161

/-!
# The rows 1352 to 1359 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1352` to `1359` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1352` to `fourth1359` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth169_spec` (one example): `fourthTest j` passes for the rows `1352` to `1359`.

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

/-- The tests of the fourth differences of the row `1352` pass on the stored numbers of the
rows `1350`, `1351`, `1352`, `1353`, `1354`. -/
theorem fourth1352 :
    fourthInner entries1350 entries1351 entries1352 entries1353 entries1354 = true := by
  cega

/-- The tests of the fourth differences of the row `1353` pass on the stored numbers of the
rows `1351`, `1352`, `1353`, `1354`, `1355`. -/
theorem fourth1353 :
    fourthInner entries1351 entries1352 entries1353 entries1354 entries1355 = true := by
  cega

/-- The tests of the fourth differences of the row `1354` pass on the stored numbers of the
rows `1352`, `1353`, `1354`, `1355`, `1356`. -/
theorem fourth1354 :
    fourthInner entries1352 entries1353 entries1354 entries1355 entries1356 = true := by
  cega

/-- The tests of the fourth differences of the row `1355` pass on the stored numbers of the
rows `1353`, `1354`, `1355`, `1356`, `1357`. -/
theorem fourth1355 :
    fourthInner entries1353 entries1354 entries1355 entries1356 entries1357 = true := by
  cega

/-- The tests of the fourth differences of the row `1356` pass on the stored numbers of the
rows `1354`, `1355`, `1356`, `1357`, `1358`. -/
theorem fourth1356 :
    fourthInner entries1354 entries1355 entries1356 entries1357 entries1358 = true := by
  cega

/-- The tests of the fourth differences of the row `1357` pass on the stored numbers of the
rows `1355`, `1356`, `1357`, `1358`, `1359`. -/
theorem fourth1357 :
    fourthInner entries1355 entries1356 entries1357 entries1358 entries1359 = true := by
  cega

/-- The tests of the fourth differences of the row `1358` pass on the stored numbers of the
rows `1356`, `1357`, `1358`, `1359`, `1360`. -/
theorem fourth1358 :
    fourthInner entries1356 entries1357 entries1358 entries1359 entries1360 = true := by
  cega

/-- The tests of the fourth differences of the row `1359` pass on the stored numbers of the
rows `1357`, `1358`, `1359`, `1360`, `1361`. -/
theorem fourth1359 :
    fourthInner entries1357 entries1358 entries1359 entries1360 entries1361 = true := by
  cega

/-- The test `fourthTest j` passes for `1352 ≤ j ≤ 1359`. -/
theorem fourth169_spec (j : ℕ) (ha : 1352 ≤ j) (hb : j ≤ 1359) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1350_eq entries1351_eq entries1352_eq entries1353_eq entries1354_eq
      fourth1352
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1351_eq entries1352_eq entries1353_eq entries1354_eq entries1355_eq
      fourth1353
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1352_eq entries1353_eq entries1354_eq entries1355_eq entries1356_eq
      fourth1354
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1353_eq entries1354_eq entries1355_eq entries1356_eq entries1357_eq
      fourth1355
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1354_eq entries1355_eq entries1356_eq entries1357_eq entries1358_eq
      fourth1356
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1355_eq entries1356_eq entries1357_eq entries1358_eq entries1359_eq
      fourth1357
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1356_eq entries1357_eq entries1358_eq entries1359_eq entries1360_eq
      fourth1358
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1357_eq entries1358_eq entries1359_eq entries1360_eq entries1361_eq
      fourth1359

end NavierStokes.Nonuniqueness.Exact.November.Strain
