/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries153
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries154
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries155
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth146

/-!
# The rows 1232 to 1239 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1232` to `1239` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1232` to `fourth1239` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth154_spec` (one example): `fourthTest j` passes for the rows `1232` to `1239`.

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

/-- The tests of the fourth differences of the row `1232` pass on the stored numbers of the
rows `1230`, `1231`, `1232`, `1233`, `1234`. -/
theorem fourth1232 :
    fourthInner entries1230 entries1231 entries1232 entries1233 entries1234 = true := by
  cega

/-- The tests of the fourth differences of the row `1233` pass on the stored numbers of the
rows `1231`, `1232`, `1233`, `1234`, `1235`. -/
theorem fourth1233 :
    fourthInner entries1231 entries1232 entries1233 entries1234 entries1235 = true := by
  cega

/-- The tests of the fourth differences of the row `1234` pass on the stored numbers of the
rows `1232`, `1233`, `1234`, `1235`, `1236`. -/
theorem fourth1234 :
    fourthInner entries1232 entries1233 entries1234 entries1235 entries1236 = true := by
  cega

/-- The tests of the fourth differences of the row `1235` pass on the stored numbers of the
rows `1233`, `1234`, `1235`, `1236`, `1237`. -/
theorem fourth1235 :
    fourthInner entries1233 entries1234 entries1235 entries1236 entries1237 = true := by
  cega

/-- The tests of the fourth differences of the row `1236` pass on the stored numbers of the
rows `1234`, `1235`, `1236`, `1237`, `1238`. -/
theorem fourth1236 :
    fourthInner entries1234 entries1235 entries1236 entries1237 entries1238 = true := by
  cega

/-- The tests of the fourth differences of the row `1237` pass on the stored numbers of the
rows `1235`, `1236`, `1237`, `1238`, `1239`. -/
theorem fourth1237 :
    fourthInner entries1235 entries1236 entries1237 entries1238 entries1239 = true := by
  cega

/-- The tests of the fourth differences of the row `1238` pass on the stored numbers of the
rows `1236`, `1237`, `1238`, `1239`, `1240`. -/
theorem fourth1238 :
    fourthInner entries1236 entries1237 entries1238 entries1239 entries1240 = true := by
  cega

/-- The tests of the fourth differences of the row `1239` pass on the stored numbers of the
rows `1237`, `1238`, `1239`, `1240`, `1241`. -/
theorem fourth1239 :
    fourthInner entries1237 entries1238 entries1239 entries1240 entries1241 = true := by
  cega

/-- The test `fourthTest j` passes for `1232 ≤ j ≤ 1239`. -/
theorem fourth154_spec (j : ℕ) (ha : 1232 ≤ j) (hb : j ≤ 1239) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1230_eq entries1231_eq entries1232_eq entries1233_eq entries1234_eq
      fourth1232
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1231_eq entries1232_eq entries1233_eq entries1234_eq entries1235_eq
      fourth1233
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1232_eq entries1233_eq entries1234_eq entries1235_eq entries1236_eq
      fourth1234
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1233_eq entries1234_eq entries1235_eq entries1236_eq entries1237_eq
      fourth1235
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1234_eq entries1235_eq entries1236_eq entries1237_eq entries1238_eq
      fourth1236
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1235_eq entries1236_eq entries1237_eq entries1238_eq entries1239_eq
      fourth1237
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1236_eq entries1237_eq entries1238_eq entries1239_eq entries1240_eq
      fourth1238
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1237_eq entries1238_eq entries1239_eq entries1240_eq entries1241_eq
      fourth1239

end NavierStokes.Nonuniqueness.Exact.November.Strain
