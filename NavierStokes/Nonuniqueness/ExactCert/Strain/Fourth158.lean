/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries157
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries158
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries159
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth150

/-!
# The rows 1264 to 1271 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1264` to `1271` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1264` to `fourth1271` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth158_spec` (one example): `fourthTest j` passes for the rows `1264` to `1271`.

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

/-- The tests of the fourth differences of the row `1264` pass on the stored numbers of the
rows `1262`, `1263`, `1264`, `1265`, `1266`. -/
theorem fourth1264 :
    fourthInner entries1262 entries1263 entries1264 entries1265 entries1266 = true := by
  cega

/-- The tests of the fourth differences of the row `1265` pass on the stored numbers of the
rows `1263`, `1264`, `1265`, `1266`, `1267`. -/
theorem fourth1265 :
    fourthInner entries1263 entries1264 entries1265 entries1266 entries1267 = true := by
  cega

/-- The tests of the fourth differences of the row `1266` pass on the stored numbers of the
rows `1264`, `1265`, `1266`, `1267`, `1268`. -/
theorem fourth1266 :
    fourthInner entries1264 entries1265 entries1266 entries1267 entries1268 = true := by
  cega

/-- The tests of the fourth differences of the row `1267` pass on the stored numbers of the
rows `1265`, `1266`, `1267`, `1268`, `1269`. -/
theorem fourth1267 :
    fourthInner entries1265 entries1266 entries1267 entries1268 entries1269 = true := by
  cega

/-- The tests of the fourth differences of the row `1268` pass on the stored numbers of the
rows `1266`, `1267`, `1268`, `1269`, `1270`. -/
theorem fourth1268 :
    fourthInner entries1266 entries1267 entries1268 entries1269 entries1270 = true := by
  cega

/-- The tests of the fourth differences of the row `1269` pass on the stored numbers of the
rows `1267`, `1268`, `1269`, `1270`, `1271`. -/
theorem fourth1269 :
    fourthInner entries1267 entries1268 entries1269 entries1270 entries1271 = true := by
  cega

/-- The tests of the fourth differences of the row `1270` pass on the stored numbers of the
rows `1268`, `1269`, `1270`, `1271`, `1272`. -/
theorem fourth1270 :
    fourthInner entries1268 entries1269 entries1270 entries1271 entries1272 = true := by
  cega

/-- The tests of the fourth differences of the row `1271` pass on the stored numbers of the
rows `1269`, `1270`, `1271`, `1272`, `1273`. -/
theorem fourth1271 :
    fourthInner entries1269 entries1270 entries1271 entries1272 entries1273 = true := by
  cega

/-- The test `fourthTest j` passes for `1264 ≤ j ≤ 1271`. -/
theorem fourth158_spec (j : ℕ) (ha : 1264 ≤ j) (hb : j ≤ 1271) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1262_eq entries1263_eq entries1264_eq entries1265_eq entries1266_eq
      fourth1264
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1263_eq entries1264_eq entries1265_eq entries1266_eq entries1267_eq
      fourth1265
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1264_eq entries1265_eq entries1266_eq entries1267_eq entries1268_eq
      fourth1266
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1265_eq entries1266_eq entries1267_eq entries1268_eq entries1269_eq
      fourth1267
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1266_eq entries1267_eq entries1268_eq entries1269_eq entries1270_eq
      fourth1268
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1267_eq entries1268_eq entries1269_eq entries1270_eq entries1271_eq
      fourth1269
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1268_eq entries1269_eq entries1270_eq entries1271_eq entries1272_eq
      fourth1270
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1269_eq entries1270_eq entries1271_eq entries1272_eq entries1273_eq
      fourth1271

end NavierStokes.Nonuniqueness.Exact.November.Strain
