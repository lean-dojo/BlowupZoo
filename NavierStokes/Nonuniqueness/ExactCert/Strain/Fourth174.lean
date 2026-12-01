/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries173
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries174
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries175
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth166

/-!
# The rows 1392 to 1399 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1392` to `1399` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1392` to `fourth1399` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth174_spec` (one example): `fourthTest j` passes for the rows `1392` to `1399`.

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

/-- The tests of the fourth differences of the row `1392` pass on the stored numbers of the
rows `1390`, `1391`, `1392`, `1393`, `1394`. -/
theorem fourth1392 :
    fourthInner entries1390 entries1391 entries1392 entries1393 entries1394 = true := by
  cega

/-- The tests of the fourth differences of the row `1393` pass on the stored numbers of the
rows `1391`, `1392`, `1393`, `1394`, `1395`. -/
theorem fourth1393 :
    fourthInner entries1391 entries1392 entries1393 entries1394 entries1395 = true := by
  cega

/-- The tests of the fourth differences of the row `1394` pass on the stored numbers of the
rows `1392`, `1393`, `1394`, `1395`, `1396`. -/
theorem fourth1394 :
    fourthInner entries1392 entries1393 entries1394 entries1395 entries1396 = true := by
  cega

/-- The tests of the fourth differences of the row `1395` pass on the stored numbers of the
rows `1393`, `1394`, `1395`, `1396`, `1397`. -/
theorem fourth1395 :
    fourthInner entries1393 entries1394 entries1395 entries1396 entries1397 = true := by
  cega

/-- The tests of the fourth differences of the row `1396` pass on the stored numbers of the
rows `1394`, `1395`, `1396`, `1397`, `1398`. -/
theorem fourth1396 :
    fourthInner entries1394 entries1395 entries1396 entries1397 entries1398 = true := by
  cega

/-- The tests of the fourth differences of the row `1397` pass on the stored numbers of the
rows `1395`, `1396`, `1397`, `1398`, `1399`. -/
theorem fourth1397 :
    fourthInner entries1395 entries1396 entries1397 entries1398 entries1399 = true := by
  cega

/-- The tests of the fourth differences of the row `1398` pass on the stored numbers of the
rows `1396`, `1397`, `1398`, `1399`, `1400`. -/
theorem fourth1398 :
    fourthInner entries1396 entries1397 entries1398 entries1399 entries1400 = true := by
  cega

/-- The tests of the fourth differences of the row `1399` pass on the stored numbers of the
rows `1397`, `1398`, `1399`, `1400`, `1401`. -/
theorem fourth1399 :
    fourthInner entries1397 entries1398 entries1399 entries1400 entries1401 = true := by
  cega

/-- The test `fourthTest j` passes for `1392 ≤ j ≤ 1399`. -/
theorem fourth174_spec (j : ℕ) (ha : 1392 ≤ j) (hb : j ≤ 1399) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1390_eq entries1391_eq entries1392_eq entries1393_eq entries1394_eq
      fourth1392
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1391_eq entries1392_eq entries1393_eq entries1394_eq entries1395_eq
      fourth1393
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1392_eq entries1393_eq entries1394_eq entries1395_eq entries1396_eq
      fourth1394
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1393_eq entries1394_eq entries1395_eq entries1396_eq entries1397_eq
      fourth1395
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1394_eq entries1395_eq entries1396_eq entries1397_eq entries1398_eq
      fourth1396
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1395_eq entries1396_eq entries1397_eq entries1398_eq entries1399_eq
      fourth1397
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1396_eq entries1397_eq entries1398_eq entries1399_eq entries1400_eq
      fourth1398
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1397_eq entries1398_eq entries1399_eq entries1400_eq entries1401_eq
      fourth1399

end NavierStokes.Nonuniqueness.Exact.November.Strain
