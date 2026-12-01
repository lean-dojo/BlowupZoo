/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries170
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries171
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries172
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth163

/-!
# The rows 1368 to 1375 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1368` to `1375` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1368` to `fourth1375` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth171_spec` (one example): `fourthTest j` passes for the rows `1368` to `1375`.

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

/-- The tests of the fourth differences of the row `1368` pass on the stored numbers of the
rows `1366`, `1367`, `1368`, `1369`, `1370`. -/
theorem fourth1368 :
    fourthInner entries1366 entries1367 entries1368 entries1369 entries1370 = true := by
  cega

/-- The tests of the fourth differences of the row `1369` pass on the stored numbers of the
rows `1367`, `1368`, `1369`, `1370`, `1371`. -/
theorem fourth1369 :
    fourthInner entries1367 entries1368 entries1369 entries1370 entries1371 = true := by
  cega

/-- The tests of the fourth differences of the row `1370` pass on the stored numbers of the
rows `1368`, `1369`, `1370`, `1371`, `1372`. -/
theorem fourth1370 :
    fourthInner entries1368 entries1369 entries1370 entries1371 entries1372 = true := by
  cega

/-- The tests of the fourth differences of the row `1371` pass on the stored numbers of the
rows `1369`, `1370`, `1371`, `1372`, `1373`. -/
theorem fourth1371 :
    fourthInner entries1369 entries1370 entries1371 entries1372 entries1373 = true := by
  cega

/-- The tests of the fourth differences of the row `1372` pass on the stored numbers of the
rows `1370`, `1371`, `1372`, `1373`, `1374`. -/
theorem fourth1372 :
    fourthInner entries1370 entries1371 entries1372 entries1373 entries1374 = true := by
  cega

/-- The tests of the fourth differences of the row `1373` pass on the stored numbers of the
rows `1371`, `1372`, `1373`, `1374`, `1375`. -/
theorem fourth1373 :
    fourthInner entries1371 entries1372 entries1373 entries1374 entries1375 = true := by
  cega

/-- The tests of the fourth differences of the row `1374` pass on the stored numbers of the
rows `1372`, `1373`, `1374`, `1375`, `1376`. -/
theorem fourth1374 :
    fourthInner entries1372 entries1373 entries1374 entries1375 entries1376 = true := by
  cega

/-- The tests of the fourth differences of the row `1375` pass on the stored numbers of the
rows `1373`, `1374`, `1375`, `1376`, `1377`. -/
theorem fourth1375 :
    fourthInner entries1373 entries1374 entries1375 entries1376 entries1377 = true := by
  cega

/-- The test `fourthTest j` passes for `1368 ≤ j ≤ 1375`. -/
theorem fourth171_spec (j : ℕ) (ha : 1368 ≤ j) (hb : j ≤ 1375) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1366_eq entries1367_eq entries1368_eq entries1369_eq entries1370_eq
      fourth1368
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1367_eq entries1368_eq entries1369_eq entries1370_eq entries1371_eq
      fourth1369
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1368_eq entries1369_eq entries1370_eq entries1371_eq entries1372_eq
      fourth1370
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1369_eq entries1370_eq entries1371_eq entries1372_eq entries1373_eq
      fourth1371
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1370_eq entries1371_eq entries1372_eq entries1373_eq entries1374_eq
      fourth1372
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1371_eq entries1372_eq entries1373_eq entries1374_eq entries1375_eq
      fourth1373
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1372_eq entries1373_eq entries1374_eq entries1375_eq entries1376_eq
      fourth1374
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1373_eq entries1374_eq entries1375_eq entries1376_eq entries1377_eq
      fourth1375

end NavierStokes.Nonuniqueness.Exact.November.Strain
