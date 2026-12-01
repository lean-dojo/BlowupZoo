/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries148
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries149
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries150
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth141

/-!
# The rows 1192 to 1199 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1192` to `1199` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1192` to `fourth1199` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth149_spec` (one example): `fourthTest j` passes for the rows `1192` to `1199`.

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

/-- The tests of the fourth differences of the row `1192` pass on the stored numbers of the
rows `1190`, `1191`, `1192`, `1193`, `1194`. -/
theorem fourth1192 :
    fourthInner entries1190 entries1191 entries1192 entries1193 entries1194 = true := by
  cega

/-- The tests of the fourth differences of the row `1193` pass on the stored numbers of the
rows `1191`, `1192`, `1193`, `1194`, `1195`. -/
theorem fourth1193 :
    fourthInner entries1191 entries1192 entries1193 entries1194 entries1195 = true := by
  cega

/-- The tests of the fourth differences of the row `1194` pass on the stored numbers of the
rows `1192`, `1193`, `1194`, `1195`, `1196`. -/
theorem fourth1194 :
    fourthInner entries1192 entries1193 entries1194 entries1195 entries1196 = true := by
  cega

/-- The tests of the fourth differences of the row `1195` pass on the stored numbers of the
rows `1193`, `1194`, `1195`, `1196`, `1197`. -/
theorem fourth1195 :
    fourthInner entries1193 entries1194 entries1195 entries1196 entries1197 = true := by
  cega

/-- The tests of the fourth differences of the row `1196` pass on the stored numbers of the
rows `1194`, `1195`, `1196`, `1197`, `1198`. -/
theorem fourth1196 :
    fourthInner entries1194 entries1195 entries1196 entries1197 entries1198 = true := by
  cega

/-- The tests of the fourth differences of the row `1197` pass on the stored numbers of the
rows `1195`, `1196`, `1197`, `1198`, `1199`. -/
theorem fourth1197 :
    fourthInner entries1195 entries1196 entries1197 entries1198 entries1199 = true := by
  cega

/-- The tests of the fourth differences of the row `1198` pass on the stored numbers of the
rows `1196`, `1197`, `1198`, `1199`, `1200`. -/
theorem fourth1198 :
    fourthInner entries1196 entries1197 entries1198 entries1199 entries1200 = true := by
  cega

/-- The tests of the fourth differences of the row `1199` pass on the stored numbers of the
rows `1197`, `1198`, `1199`, `1200`, `1201`. -/
theorem fourth1199 :
    fourthInner entries1197 entries1198 entries1199 entries1200 entries1201 = true := by
  cega

/-- The test `fourthTest j` passes for `1192 ≤ j ≤ 1199`. -/
theorem fourth149_spec (j : ℕ) (ha : 1192 ≤ j) (hb : j ≤ 1199) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1190_eq entries1191_eq entries1192_eq entries1193_eq entries1194_eq
      fourth1192
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1191_eq entries1192_eq entries1193_eq entries1194_eq entries1195_eq
      fourth1193
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1192_eq entries1193_eq entries1194_eq entries1195_eq entries1196_eq
      fourth1194
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1193_eq entries1194_eq entries1195_eq entries1196_eq entries1197_eq
      fourth1195
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1194_eq entries1195_eq entries1196_eq entries1197_eq entries1198_eq
      fourth1196
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1195_eq entries1196_eq entries1197_eq entries1198_eq entries1199_eq
      fourth1197
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1196_eq entries1197_eq entries1198_eq entries1199_eq entries1200_eq
      fourth1198
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1197_eq entries1198_eq entries1199_eq entries1200_eq entries1201_eq
      fourth1199

end NavierStokes.Nonuniqueness.Exact.November.Strain
