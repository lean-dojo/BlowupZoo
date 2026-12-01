/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries161
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries162
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries163
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth154

/-!
# The rows 1296 to 1303 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1296` to `1303` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1296` to `fourth1303` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth162_spec` (one example): `fourthTest j` passes for the rows `1296` to `1303`.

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

/-- The tests of the fourth differences of the row `1296` pass on the stored numbers of the
rows `1294`, `1295`, `1296`, `1297`, `1298`. -/
theorem fourth1296 :
    fourthInner entries1294 entries1295 entries1296 entries1297 entries1298 = true := by
  cega

/-- The tests of the fourth differences of the row `1297` pass on the stored numbers of the
rows `1295`, `1296`, `1297`, `1298`, `1299`. -/
theorem fourth1297 :
    fourthInner entries1295 entries1296 entries1297 entries1298 entries1299 = true := by
  cega

/-- The tests of the fourth differences of the row `1298` pass on the stored numbers of the
rows `1296`, `1297`, `1298`, `1299`, `1300`. -/
theorem fourth1298 :
    fourthInner entries1296 entries1297 entries1298 entries1299 entries1300 = true := by
  cega

/-- The tests of the fourth differences of the row `1299` pass on the stored numbers of the
rows `1297`, `1298`, `1299`, `1300`, `1301`. -/
theorem fourth1299 :
    fourthInner entries1297 entries1298 entries1299 entries1300 entries1301 = true := by
  cega

/-- The tests of the fourth differences of the row `1300` pass on the stored numbers of the
rows `1298`, `1299`, `1300`, `1301`, `1302`. -/
theorem fourth1300 :
    fourthInner entries1298 entries1299 entries1300 entries1301 entries1302 = true := by
  cega

/-- The tests of the fourth differences of the row `1301` pass on the stored numbers of the
rows `1299`, `1300`, `1301`, `1302`, `1303`. -/
theorem fourth1301 :
    fourthInner entries1299 entries1300 entries1301 entries1302 entries1303 = true := by
  cega

/-- The tests of the fourth differences of the row `1302` pass on the stored numbers of the
rows `1300`, `1301`, `1302`, `1303`, `1304`. -/
theorem fourth1302 :
    fourthInner entries1300 entries1301 entries1302 entries1303 entries1304 = true := by
  cega

/-- The tests of the fourth differences of the row `1303` pass on the stored numbers of the
rows `1301`, `1302`, `1303`, `1304`, `1305`. -/
theorem fourth1303 :
    fourthInner entries1301 entries1302 entries1303 entries1304 entries1305 = true := by
  cega

/-- The test `fourthTest j` passes for `1296 ≤ j ≤ 1303`. -/
theorem fourth162_spec (j : ℕ) (ha : 1296 ≤ j) (hb : j ≤ 1303) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1294_eq entries1295_eq entries1296_eq entries1297_eq entries1298_eq
      fourth1296
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1295_eq entries1296_eq entries1297_eq entries1298_eq entries1299_eq
      fourth1297
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1296_eq entries1297_eq entries1298_eq entries1299_eq entries1300_eq
      fourth1298
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1297_eq entries1298_eq entries1299_eq entries1300_eq entries1301_eq
      fourth1299
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1298_eq entries1299_eq entries1300_eq entries1301_eq entries1302_eq
      fourth1300
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1299_eq entries1300_eq entries1301_eq entries1302_eq entries1303_eq
      fourth1301
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1300_eq entries1301_eq entries1302_eq entries1303_eq entries1304_eq
      fourth1302
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1301_eq entries1302_eq entries1303_eq entries1304_eq entries1305_eq
      fourth1303

end NavierStokes.Nonuniqueness.Exact.November.Strain
