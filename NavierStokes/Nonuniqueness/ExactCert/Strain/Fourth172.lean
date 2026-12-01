/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries171
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries172
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries173
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth164

/-!
# The rows 1376 to 1383 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1376` to `1383` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1376` to `fourth1383` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth172_spec` (one example): `fourthTest j` passes for the rows `1376` to `1383`.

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

/-- The tests of the fourth differences of the row `1376` pass on the stored numbers of the
rows `1374`, `1375`, `1376`, `1377`, `1378`. -/
theorem fourth1376 :
    fourthInner entries1374 entries1375 entries1376 entries1377 entries1378 = true := by
  cega

/-- The tests of the fourth differences of the row `1377` pass on the stored numbers of the
rows `1375`, `1376`, `1377`, `1378`, `1379`. -/
theorem fourth1377 :
    fourthInner entries1375 entries1376 entries1377 entries1378 entries1379 = true := by
  cega

/-- The tests of the fourth differences of the row `1378` pass on the stored numbers of the
rows `1376`, `1377`, `1378`, `1379`, `1380`. -/
theorem fourth1378 :
    fourthInner entries1376 entries1377 entries1378 entries1379 entries1380 = true := by
  cega

/-- The tests of the fourth differences of the row `1379` pass on the stored numbers of the
rows `1377`, `1378`, `1379`, `1380`, `1381`. -/
theorem fourth1379 :
    fourthInner entries1377 entries1378 entries1379 entries1380 entries1381 = true := by
  cega

/-- The tests of the fourth differences of the row `1380` pass on the stored numbers of the
rows `1378`, `1379`, `1380`, `1381`, `1382`. -/
theorem fourth1380 :
    fourthInner entries1378 entries1379 entries1380 entries1381 entries1382 = true := by
  cega

/-- The tests of the fourth differences of the row `1381` pass on the stored numbers of the
rows `1379`, `1380`, `1381`, `1382`, `1383`. -/
theorem fourth1381 :
    fourthInner entries1379 entries1380 entries1381 entries1382 entries1383 = true := by
  cega

/-- The tests of the fourth differences of the row `1382` pass on the stored numbers of the
rows `1380`, `1381`, `1382`, `1383`, `1384`. -/
theorem fourth1382 :
    fourthInner entries1380 entries1381 entries1382 entries1383 entries1384 = true := by
  cega

/-- The tests of the fourth differences of the row `1383` pass on the stored numbers of the
rows `1381`, `1382`, `1383`, `1384`, `1385`. -/
theorem fourth1383 :
    fourthInner entries1381 entries1382 entries1383 entries1384 entries1385 = true := by
  cega

/-- The test `fourthTest j` passes for `1376 ≤ j ≤ 1383`. -/
theorem fourth172_spec (j : ℕ) (ha : 1376 ≤ j) (hb : j ≤ 1383) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1374_eq entries1375_eq entries1376_eq entries1377_eq entries1378_eq
      fourth1376
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1375_eq entries1376_eq entries1377_eq entries1378_eq entries1379_eq
      fourth1377
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1376_eq entries1377_eq entries1378_eq entries1379_eq entries1380_eq
      fourth1378
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1377_eq entries1378_eq entries1379_eq entries1380_eq entries1381_eq
      fourth1379
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1378_eq entries1379_eq entries1380_eq entries1381_eq entries1382_eq
      fourth1380
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1379_eq entries1380_eq entries1381_eq entries1382_eq entries1383_eq
      fourth1381
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1380_eq entries1381_eq entries1382_eq entries1383_eq entries1384_eq
      fourth1382
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1381_eq entries1382_eq entries1383_eq entries1384_eq entries1385_eq
      fourth1383

end NavierStokes.Nonuniqueness.Exact.November.Strain
