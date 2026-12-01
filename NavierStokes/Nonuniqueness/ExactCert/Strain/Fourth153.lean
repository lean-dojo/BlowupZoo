/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries152
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries153
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries154
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth145

/-!
# The rows 1224 to 1231 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1224` to `1231` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1224` to `fourth1231` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth153_spec` (one example): `fourthTest j` passes for the rows `1224` to `1231`.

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

/-- The tests of the fourth differences of the row `1224` pass on the stored numbers of the
rows `1222`, `1223`, `1224`, `1225`, `1226`. -/
theorem fourth1224 :
    fourthInner entries1222 entries1223 entries1224 entries1225 entries1226 = true := by
  cega

/-- The tests of the fourth differences of the row `1225` pass on the stored numbers of the
rows `1223`, `1224`, `1225`, `1226`, `1227`. -/
theorem fourth1225 :
    fourthInner entries1223 entries1224 entries1225 entries1226 entries1227 = true := by
  cega

/-- The tests of the fourth differences of the row `1226` pass on the stored numbers of the
rows `1224`, `1225`, `1226`, `1227`, `1228`. -/
theorem fourth1226 :
    fourthInner entries1224 entries1225 entries1226 entries1227 entries1228 = true := by
  cega

/-- The tests of the fourth differences of the row `1227` pass on the stored numbers of the
rows `1225`, `1226`, `1227`, `1228`, `1229`. -/
theorem fourth1227 :
    fourthInner entries1225 entries1226 entries1227 entries1228 entries1229 = true := by
  cega

/-- The tests of the fourth differences of the row `1228` pass on the stored numbers of the
rows `1226`, `1227`, `1228`, `1229`, `1230`. -/
theorem fourth1228 :
    fourthInner entries1226 entries1227 entries1228 entries1229 entries1230 = true := by
  cega

/-- The tests of the fourth differences of the row `1229` pass on the stored numbers of the
rows `1227`, `1228`, `1229`, `1230`, `1231`. -/
theorem fourth1229 :
    fourthInner entries1227 entries1228 entries1229 entries1230 entries1231 = true := by
  cega

/-- The tests of the fourth differences of the row `1230` pass on the stored numbers of the
rows `1228`, `1229`, `1230`, `1231`, `1232`. -/
theorem fourth1230 :
    fourthInner entries1228 entries1229 entries1230 entries1231 entries1232 = true := by
  cega

/-- The tests of the fourth differences of the row `1231` pass on the stored numbers of the
rows `1229`, `1230`, `1231`, `1232`, `1233`. -/
theorem fourth1231 :
    fourthInner entries1229 entries1230 entries1231 entries1232 entries1233 = true := by
  cega

/-- The test `fourthTest j` passes for `1224 ≤ j ≤ 1231`. -/
theorem fourth153_spec (j : ℕ) (ha : 1224 ≤ j) (hb : j ≤ 1231) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1222_eq entries1223_eq entries1224_eq entries1225_eq entries1226_eq
      fourth1224
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1223_eq entries1224_eq entries1225_eq entries1226_eq entries1227_eq
      fourth1225
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1224_eq entries1225_eq entries1226_eq entries1227_eq entries1228_eq
      fourth1226
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1225_eq entries1226_eq entries1227_eq entries1228_eq entries1229_eq
      fourth1227
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1226_eq entries1227_eq entries1228_eq entries1229_eq entries1230_eq
      fourth1228
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1227_eq entries1228_eq entries1229_eq entries1230_eq entries1231_eq
      fourth1229
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1228_eq entries1229_eq entries1230_eq entries1231_eq entries1232_eq
      fourth1230
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1229_eq entries1230_eq entries1231_eq entries1232_eq entries1233_eq
      fourth1231

end NavierStokes.Nonuniqueness.Exact.November.Strain
