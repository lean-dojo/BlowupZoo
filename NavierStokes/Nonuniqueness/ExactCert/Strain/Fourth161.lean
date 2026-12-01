/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries160
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries161
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries162
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth153

/-!
# The rows 1288 to 1295 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1288` to `1295` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1288` to `fourth1295` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth161_spec` (one example): `fourthTest j` passes for the rows `1288` to `1295`.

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

/-- The tests of the fourth differences of the row `1288` pass on the stored numbers of the
rows `1286`, `1287`, `1288`, `1289`, `1290`. -/
theorem fourth1288 :
    fourthInner entries1286 entries1287 entries1288 entries1289 entries1290 = true := by
  cega

/-- The tests of the fourth differences of the row `1289` pass on the stored numbers of the
rows `1287`, `1288`, `1289`, `1290`, `1291`. -/
theorem fourth1289 :
    fourthInner entries1287 entries1288 entries1289 entries1290 entries1291 = true := by
  cega

/-- The tests of the fourth differences of the row `1290` pass on the stored numbers of the
rows `1288`, `1289`, `1290`, `1291`, `1292`. -/
theorem fourth1290 :
    fourthInner entries1288 entries1289 entries1290 entries1291 entries1292 = true := by
  cega

/-- The tests of the fourth differences of the row `1291` pass on the stored numbers of the
rows `1289`, `1290`, `1291`, `1292`, `1293`. -/
theorem fourth1291 :
    fourthInner entries1289 entries1290 entries1291 entries1292 entries1293 = true := by
  cega

/-- The tests of the fourth differences of the row `1292` pass on the stored numbers of the
rows `1290`, `1291`, `1292`, `1293`, `1294`. -/
theorem fourth1292 :
    fourthInner entries1290 entries1291 entries1292 entries1293 entries1294 = true := by
  cega

/-- The tests of the fourth differences of the row `1293` pass on the stored numbers of the
rows `1291`, `1292`, `1293`, `1294`, `1295`. -/
theorem fourth1293 :
    fourthInner entries1291 entries1292 entries1293 entries1294 entries1295 = true := by
  cega

/-- The tests of the fourth differences of the row `1294` pass on the stored numbers of the
rows `1292`, `1293`, `1294`, `1295`, `1296`. -/
theorem fourth1294 :
    fourthInner entries1292 entries1293 entries1294 entries1295 entries1296 = true := by
  cega

/-- The tests of the fourth differences of the row `1295` pass on the stored numbers of the
rows `1293`, `1294`, `1295`, `1296`, `1297`. -/
theorem fourth1295 :
    fourthInner entries1293 entries1294 entries1295 entries1296 entries1297 = true := by
  cega

/-- The test `fourthTest j` passes for `1288 ≤ j ≤ 1295`. -/
theorem fourth161_spec (j : ℕ) (ha : 1288 ≤ j) (hb : j ≤ 1295) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1286_eq entries1287_eq entries1288_eq entries1289_eq entries1290_eq
      fourth1288
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1287_eq entries1288_eq entries1289_eq entries1290_eq entries1291_eq
      fourth1289
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1288_eq entries1289_eq entries1290_eq entries1291_eq entries1292_eq
      fourth1290
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1289_eq entries1290_eq entries1291_eq entries1292_eq entries1293_eq
      fourth1291
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1290_eq entries1291_eq entries1292_eq entries1293_eq entries1294_eq
      fourth1292
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1291_eq entries1292_eq entries1293_eq entries1294_eq entries1295_eq
      fourth1293
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1292_eq entries1293_eq entries1294_eq entries1295_eq entries1296_eq
      fourth1294
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1293_eq entries1294_eq entries1295_eq entries1296_eq entries1297_eq
      fourth1295

end NavierStokes.Nonuniqueness.Exact.November.Strain
