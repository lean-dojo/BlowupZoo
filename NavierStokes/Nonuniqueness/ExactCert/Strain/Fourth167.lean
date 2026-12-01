/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries166
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries167
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries168
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth159

/-!
# The rows 1336 to 1343 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1336` to `1343` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1336` to `fourth1343` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth167_spec` (one example): `fourthTest j` passes for the rows `1336` to `1343`.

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

/-- The tests of the fourth differences of the row `1336` pass on the stored numbers of the
rows `1334`, `1335`, `1336`, `1337`, `1338`. -/
theorem fourth1336 :
    fourthInner entries1334 entries1335 entries1336 entries1337 entries1338 = true := by
  cega

/-- The tests of the fourth differences of the row `1337` pass on the stored numbers of the
rows `1335`, `1336`, `1337`, `1338`, `1339`. -/
theorem fourth1337 :
    fourthInner entries1335 entries1336 entries1337 entries1338 entries1339 = true := by
  cega

/-- The tests of the fourth differences of the row `1338` pass on the stored numbers of the
rows `1336`, `1337`, `1338`, `1339`, `1340`. -/
theorem fourth1338 :
    fourthInner entries1336 entries1337 entries1338 entries1339 entries1340 = true := by
  cega

/-- The tests of the fourth differences of the row `1339` pass on the stored numbers of the
rows `1337`, `1338`, `1339`, `1340`, `1341`. -/
theorem fourth1339 :
    fourthInner entries1337 entries1338 entries1339 entries1340 entries1341 = true := by
  cega

/-- The tests of the fourth differences of the row `1340` pass on the stored numbers of the
rows `1338`, `1339`, `1340`, `1341`, `1342`. -/
theorem fourth1340 :
    fourthInner entries1338 entries1339 entries1340 entries1341 entries1342 = true := by
  cega

/-- The tests of the fourth differences of the row `1341` pass on the stored numbers of the
rows `1339`, `1340`, `1341`, `1342`, `1343`. -/
theorem fourth1341 :
    fourthInner entries1339 entries1340 entries1341 entries1342 entries1343 = true := by
  cega

/-- The tests of the fourth differences of the row `1342` pass on the stored numbers of the
rows `1340`, `1341`, `1342`, `1343`, `1344`. -/
theorem fourth1342 :
    fourthInner entries1340 entries1341 entries1342 entries1343 entries1344 = true := by
  cega

/-- The tests of the fourth differences of the row `1343` pass on the stored numbers of the
rows `1341`, `1342`, `1343`, `1344`, `1345`. -/
theorem fourth1343 :
    fourthInner entries1341 entries1342 entries1343 entries1344 entries1345 = true := by
  cega

/-- The test `fourthTest j` passes for `1336 ≤ j ≤ 1343`. -/
theorem fourth167_spec (j : ℕ) (ha : 1336 ≤ j) (hb : j ≤ 1343) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1334_eq entries1335_eq entries1336_eq entries1337_eq entries1338_eq
      fourth1336
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1335_eq entries1336_eq entries1337_eq entries1338_eq entries1339_eq
      fourth1337
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1336_eq entries1337_eq entries1338_eq entries1339_eq entries1340_eq
      fourth1338
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1337_eq entries1338_eq entries1339_eq entries1340_eq entries1341_eq
      fourth1339
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1338_eq entries1339_eq entries1340_eq entries1341_eq entries1342_eq
      fourth1340
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1339_eq entries1340_eq entries1341_eq entries1342_eq entries1343_eq
      fourth1341
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1340_eq entries1341_eq entries1342_eq entries1343_eq entries1344_eq
      fourth1342
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1341_eq entries1342_eq entries1343_eq entries1344_eq entries1345_eq
      fourth1343

end NavierStokes.Nonuniqueness.Exact.November.Strain
