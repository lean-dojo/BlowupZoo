/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries154
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries155
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries156
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth147

/-!
# The rows 1240 to 1247 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1240` to `1247` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1240` to `fourth1247` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth155_spec` (one example): `fourthTest j` passes for the rows `1240` to `1247`.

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

/-- The tests of the fourth differences of the row `1240` pass on the stored numbers of the
rows `1238`, `1239`, `1240`, `1241`, `1242`. -/
theorem fourth1240 :
    fourthInner entries1238 entries1239 entries1240 entries1241 entries1242 = true := by
  cega

/-- The tests of the fourth differences of the row `1241` pass on the stored numbers of the
rows `1239`, `1240`, `1241`, `1242`, `1243`. -/
theorem fourth1241 :
    fourthInner entries1239 entries1240 entries1241 entries1242 entries1243 = true := by
  cega

/-- The tests of the fourth differences of the row `1242` pass on the stored numbers of the
rows `1240`, `1241`, `1242`, `1243`, `1244`. -/
theorem fourth1242 :
    fourthInner entries1240 entries1241 entries1242 entries1243 entries1244 = true := by
  cega

/-- The tests of the fourth differences of the row `1243` pass on the stored numbers of the
rows `1241`, `1242`, `1243`, `1244`, `1245`. -/
theorem fourth1243 :
    fourthInner entries1241 entries1242 entries1243 entries1244 entries1245 = true := by
  cega

/-- The tests of the fourth differences of the row `1244` pass on the stored numbers of the
rows `1242`, `1243`, `1244`, `1245`, `1246`. -/
theorem fourth1244 :
    fourthInner entries1242 entries1243 entries1244 entries1245 entries1246 = true := by
  cega

/-- The tests of the fourth differences of the row `1245` pass on the stored numbers of the
rows `1243`, `1244`, `1245`, `1246`, `1247`. -/
theorem fourth1245 :
    fourthInner entries1243 entries1244 entries1245 entries1246 entries1247 = true := by
  cega

/-- The tests of the fourth differences of the row `1246` pass on the stored numbers of the
rows `1244`, `1245`, `1246`, `1247`, `1248`. -/
theorem fourth1246 :
    fourthInner entries1244 entries1245 entries1246 entries1247 entries1248 = true := by
  cega

/-- The tests of the fourth differences of the row `1247` pass on the stored numbers of the
rows `1245`, `1246`, `1247`, `1248`, `1249`. -/
theorem fourth1247 :
    fourthInner entries1245 entries1246 entries1247 entries1248 entries1249 = true := by
  cega

/-- The test `fourthTest j` passes for `1240 ≤ j ≤ 1247`. -/
theorem fourth155_spec (j : ℕ) (ha : 1240 ≤ j) (hb : j ≤ 1247) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1238_eq entries1239_eq entries1240_eq entries1241_eq entries1242_eq
      fourth1240
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1239_eq entries1240_eq entries1241_eq entries1242_eq entries1243_eq
      fourth1241
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1240_eq entries1241_eq entries1242_eq entries1243_eq entries1244_eq
      fourth1242
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1241_eq entries1242_eq entries1243_eq entries1244_eq entries1245_eq
      fourth1243
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1242_eq entries1243_eq entries1244_eq entries1245_eq entries1246_eq
      fourth1244
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1243_eq entries1244_eq entries1245_eq entries1246_eq entries1247_eq
      fourth1245
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1244_eq entries1245_eq entries1246_eq entries1247_eq entries1248_eq
      fourth1246
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1245_eq entries1246_eq entries1247_eq entries1248_eq entries1249_eq
      fourth1247

end NavierStokes.Nonuniqueness.Exact.November.Strain
