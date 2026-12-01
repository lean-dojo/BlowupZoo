/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries158
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries159
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries160
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth151

/-!
# The rows 1272 to 1279 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1272` to `1279` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1272` to `fourth1279` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth159_spec` (one example): `fourthTest j` passes for the rows `1272` to `1279`.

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

/-- The tests of the fourth differences of the row `1272` pass on the stored numbers of the
rows `1270`, `1271`, `1272`, `1273`, `1274`. -/
theorem fourth1272 :
    fourthInner entries1270 entries1271 entries1272 entries1273 entries1274 = true := by
  cega

/-- The tests of the fourth differences of the row `1273` pass on the stored numbers of the
rows `1271`, `1272`, `1273`, `1274`, `1275`. -/
theorem fourth1273 :
    fourthInner entries1271 entries1272 entries1273 entries1274 entries1275 = true := by
  cega

/-- The tests of the fourth differences of the row `1274` pass on the stored numbers of the
rows `1272`, `1273`, `1274`, `1275`, `1276`. -/
theorem fourth1274 :
    fourthInner entries1272 entries1273 entries1274 entries1275 entries1276 = true := by
  cega

/-- The tests of the fourth differences of the row `1275` pass on the stored numbers of the
rows `1273`, `1274`, `1275`, `1276`, `1277`. -/
theorem fourth1275 :
    fourthInner entries1273 entries1274 entries1275 entries1276 entries1277 = true := by
  cega

/-- The tests of the fourth differences of the row `1276` pass on the stored numbers of the
rows `1274`, `1275`, `1276`, `1277`, `1278`. -/
theorem fourth1276 :
    fourthInner entries1274 entries1275 entries1276 entries1277 entries1278 = true := by
  cega

/-- The tests of the fourth differences of the row `1277` pass on the stored numbers of the
rows `1275`, `1276`, `1277`, `1278`, `1279`. -/
theorem fourth1277 :
    fourthInner entries1275 entries1276 entries1277 entries1278 entries1279 = true := by
  cega

/-- The tests of the fourth differences of the row `1278` pass on the stored numbers of the
rows `1276`, `1277`, `1278`, `1279`, `1280`. -/
theorem fourth1278 :
    fourthInner entries1276 entries1277 entries1278 entries1279 entries1280 = true := by
  cega

/-- The tests of the fourth differences of the row `1279` pass on the stored numbers of the
rows `1277`, `1278`, `1279`, `1280`, `1281`. -/
theorem fourth1279 :
    fourthInner entries1277 entries1278 entries1279 entries1280 entries1281 = true := by
  cega

/-- The test `fourthTest j` passes for `1272 ≤ j ≤ 1279`. -/
theorem fourth159_spec (j : ℕ) (ha : 1272 ≤ j) (hb : j ≤ 1279) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1270_eq entries1271_eq entries1272_eq entries1273_eq entries1274_eq
      fourth1272
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1271_eq entries1272_eq entries1273_eq entries1274_eq entries1275_eq
      fourth1273
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1272_eq entries1273_eq entries1274_eq entries1275_eq entries1276_eq
      fourth1274
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1273_eq entries1274_eq entries1275_eq entries1276_eq entries1277_eq
      fourth1275
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1274_eq entries1275_eq entries1276_eq entries1277_eq entries1278_eq
      fourth1276
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1275_eq entries1276_eq entries1277_eq entries1278_eq entries1279_eq
      fourth1277
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1276_eq entries1277_eq entries1278_eq entries1279_eq entries1280_eq
      fourth1278
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1277_eq entries1278_eq entries1279_eq entries1280_eq entries1281_eq
      fourth1279

end NavierStokes.Nonuniqueness.Exact.November.Strain
