/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries150
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries151
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries152
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth143

/-!
# The rows 1208 to 1215 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1208` to `1215` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1208` to `fourth1215` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth151_spec` (one example): `fourthTest j` passes for the rows `1208` to `1215`.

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

/-- The tests of the fourth differences of the row `1208` pass on the stored numbers of the
rows `1206`, `1207`, `1208`, `1209`, `1210`. -/
theorem fourth1208 :
    fourthInner entries1206 entries1207 entries1208 entries1209 entries1210 = true := by
  cega

/-- The tests of the fourth differences of the row `1209` pass on the stored numbers of the
rows `1207`, `1208`, `1209`, `1210`, `1211`. -/
theorem fourth1209 :
    fourthInner entries1207 entries1208 entries1209 entries1210 entries1211 = true := by
  cega

/-- The tests of the fourth differences of the row `1210` pass on the stored numbers of the
rows `1208`, `1209`, `1210`, `1211`, `1212`. -/
theorem fourth1210 :
    fourthInner entries1208 entries1209 entries1210 entries1211 entries1212 = true := by
  cega

/-- The tests of the fourth differences of the row `1211` pass on the stored numbers of the
rows `1209`, `1210`, `1211`, `1212`, `1213`. -/
theorem fourth1211 :
    fourthInner entries1209 entries1210 entries1211 entries1212 entries1213 = true := by
  cega

/-- The tests of the fourth differences of the row `1212` pass on the stored numbers of the
rows `1210`, `1211`, `1212`, `1213`, `1214`. -/
theorem fourth1212 :
    fourthInner entries1210 entries1211 entries1212 entries1213 entries1214 = true := by
  cega

/-- The tests of the fourth differences of the row `1213` pass on the stored numbers of the
rows `1211`, `1212`, `1213`, `1214`, `1215`. -/
theorem fourth1213 :
    fourthInner entries1211 entries1212 entries1213 entries1214 entries1215 = true := by
  cega

/-- The tests of the fourth differences of the row `1214` pass on the stored numbers of the
rows `1212`, `1213`, `1214`, `1215`, `1216`. -/
theorem fourth1214 :
    fourthInner entries1212 entries1213 entries1214 entries1215 entries1216 = true := by
  cega

/-- The tests of the fourth differences of the row `1215` pass on the stored numbers of the
rows `1213`, `1214`, `1215`, `1216`, `1217`. -/
theorem fourth1215 :
    fourthInner entries1213 entries1214 entries1215 entries1216 entries1217 = true := by
  cega

/-- The test `fourthTest j` passes for `1208 ≤ j ≤ 1215`. -/
theorem fourth151_spec (j : ℕ) (ha : 1208 ≤ j) (hb : j ≤ 1215) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1206_eq entries1207_eq entries1208_eq entries1209_eq entries1210_eq
      fourth1208
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1207_eq entries1208_eq entries1209_eq entries1210_eq entries1211_eq
      fourth1209
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1208_eq entries1209_eq entries1210_eq entries1211_eq entries1212_eq
      fourth1210
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1209_eq entries1210_eq entries1211_eq entries1212_eq entries1213_eq
      fourth1211
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1210_eq entries1211_eq entries1212_eq entries1213_eq entries1214_eq
      fourth1212
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1211_eq entries1212_eq entries1213_eq entries1214_eq entries1215_eq
      fourth1213
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1212_eq entries1213_eq entries1214_eq entries1215_eq entries1216_eq
      fourth1214
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1213_eq entries1214_eq entries1215_eq entries1216_eq entries1217_eq
      fourth1215

end NavierStokes.Nonuniqueness.Exact.November.Strain
