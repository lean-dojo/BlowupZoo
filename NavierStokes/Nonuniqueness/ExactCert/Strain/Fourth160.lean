/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries159
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries160
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries161
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth152

/-!
# The rows 1280 to 1287 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1280` to `1287` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1280` to `fourth1287` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth160_spec` (one example): `fourthTest j` passes for the rows `1280` to `1287`.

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

/-- The tests of the fourth differences of the row `1280` pass on the stored numbers of the
rows `1278`, `1279`, `1280`, `1281`, `1282`. -/
theorem fourth1280 :
    fourthInner entries1278 entries1279 entries1280 entries1281 entries1282 = true := by
  cega

/-- The tests of the fourth differences of the row `1281` pass on the stored numbers of the
rows `1279`, `1280`, `1281`, `1282`, `1283`. -/
theorem fourth1281 :
    fourthInner entries1279 entries1280 entries1281 entries1282 entries1283 = true := by
  cega

/-- The tests of the fourth differences of the row `1282` pass on the stored numbers of the
rows `1280`, `1281`, `1282`, `1283`, `1284`. -/
theorem fourth1282 :
    fourthInner entries1280 entries1281 entries1282 entries1283 entries1284 = true := by
  cega

/-- The tests of the fourth differences of the row `1283` pass on the stored numbers of the
rows `1281`, `1282`, `1283`, `1284`, `1285`. -/
theorem fourth1283 :
    fourthInner entries1281 entries1282 entries1283 entries1284 entries1285 = true := by
  cega

/-- The tests of the fourth differences of the row `1284` pass on the stored numbers of the
rows `1282`, `1283`, `1284`, `1285`, `1286`. -/
theorem fourth1284 :
    fourthInner entries1282 entries1283 entries1284 entries1285 entries1286 = true := by
  cega

/-- The tests of the fourth differences of the row `1285` pass on the stored numbers of the
rows `1283`, `1284`, `1285`, `1286`, `1287`. -/
theorem fourth1285 :
    fourthInner entries1283 entries1284 entries1285 entries1286 entries1287 = true := by
  cega

/-- The tests of the fourth differences of the row `1286` pass on the stored numbers of the
rows `1284`, `1285`, `1286`, `1287`, `1288`. -/
theorem fourth1286 :
    fourthInner entries1284 entries1285 entries1286 entries1287 entries1288 = true := by
  cega

/-- The tests of the fourth differences of the row `1287` pass on the stored numbers of the
rows `1285`, `1286`, `1287`, `1288`, `1289`. -/
theorem fourth1287 :
    fourthInner entries1285 entries1286 entries1287 entries1288 entries1289 = true := by
  cega

/-- The test `fourthTest j` passes for `1280 ≤ j ≤ 1287`. -/
theorem fourth160_spec (j : ℕ) (ha : 1280 ≤ j) (hb : j ≤ 1287) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1278_eq entries1279_eq entries1280_eq entries1281_eq entries1282_eq
      fourth1280
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1279_eq entries1280_eq entries1281_eq entries1282_eq entries1283_eq
      fourth1281
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1280_eq entries1281_eq entries1282_eq entries1283_eq entries1284_eq
      fourth1282
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1281_eq entries1282_eq entries1283_eq entries1284_eq entries1285_eq
      fourth1283
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1282_eq entries1283_eq entries1284_eq entries1285_eq entries1286_eq
      fourth1284
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1283_eq entries1284_eq entries1285_eq entries1286_eq entries1287_eq
      fourth1285
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1284_eq entries1285_eq entries1286_eq entries1287_eq entries1288_eq
      fourth1286
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1285_eq entries1286_eq entries1287_eq entries1288_eq entries1289_eq
      fourth1287

end NavierStokes.Nonuniqueness.Exact.November.Strain
