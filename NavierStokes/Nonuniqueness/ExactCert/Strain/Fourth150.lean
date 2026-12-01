/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries149
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries150
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries151
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth142

/-!
# The rows 1200 to 1207 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1200` to `1207` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1200` to `fourth1207` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth150_spec` (one example): `fourthTest j` passes for the rows `1200` to `1207`.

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

/-- The tests of the fourth differences of the row `1200` pass on the stored numbers of the
rows `1198`, `1199`, `1200`, `1201`, `1202`. -/
theorem fourth1200 :
    fourthInner entries1198 entries1199 entries1200 entries1201 entries1202 = true := by
  cega

/-- The tests of the fourth differences of the row `1201` pass on the stored numbers of the
rows `1199`, `1200`, `1201`, `1202`, `1203`. -/
theorem fourth1201 :
    fourthInner entries1199 entries1200 entries1201 entries1202 entries1203 = true := by
  cega

/-- The tests of the fourth differences of the row `1202` pass on the stored numbers of the
rows `1200`, `1201`, `1202`, `1203`, `1204`. -/
theorem fourth1202 :
    fourthInner entries1200 entries1201 entries1202 entries1203 entries1204 = true := by
  cega

/-- The tests of the fourth differences of the row `1203` pass on the stored numbers of the
rows `1201`, `1202`, `1203`, `1204`, `1205`. -/
theorem fourth1203 :
    fourthInner entries1201 entries1202 entries1203 entries1204 entries1205 = true := by
  cega

/-- The tests of the fourth differences of the row `1204` pass on the stored numbers of the
rows `1202`, `1203`, `1204`, `1205`, `1206`. -/
theorem fourth1204 :
    fourthInner entries1202 entries1203 entries1204 entries1205 entries1206 = true := by
  cega

/-- The tests of the fourth differences of the row `1205` pass on the stored numbers of the
rows `1203`, `1204`, `1205`, `1206`, `1207`. -/
theorem fourth1205 :
    fourthInner entries1203 entries1204 entries1205 entries1206 entries1207 = true := by
  cega

/-- The tests of the fourth differences of the row `1206` pass on the stored numbers of the
rows `1204`, `1205`, `1206`, `1207`, `1208`. -/
theorem fourth1206 :
    fourthInner entries1204 entries1205 entries1206 entries1207 entries1208 = true := by
  cega

/-- The tests of the fourth differences of the row `1207` pass on the stored numbers of the
rows `1205`, `1206`, `1207`, `1208`, `1209`. -/
theorem fourth1207 :
    fourthInner entries1205 entries1206 entries1207 entries1208 entries1209 = true := by
  cega

/-- The test `fourthTest j` passes for `1200 ≤ j ≤ 1207`. -/
theorem fourth150_spec (j : ℕ) (ha : 1200 ≤ j) (hb : j ≤ 1207) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1198_eq entries1199_eq entries1200_eq entries1201_eq entries1202_eq
      fourth1200
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1199_eq entries1200_eq entries1201_eq entries1202_eq entries1203_eq
      fourth1201
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1200_eq entries1201_eq entries1202_eq entries1203_eq entries1204_eq
      fourth1202
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1201_eq entries1202_eq entries1203_eq entries1204_eq entries1205_eq
      fourth1203
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1202_eq entries1203_eq entries1204_eq entries1205_eq entries1206_eq
      fourth1204
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1203_eq entries1204_eq entries1205_eq entries1206_eq entries1207_eq
      fourth1205
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1204_eq entries1205_eq entries1206_eq entries1207_eq entries1208_eq
      fourth1206
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1205_eq entries1206_eq entries1207_eq entries1208_eq entries1209_eq
      fourth1207

end NavierStokes.Nonuniqueness.Exact.November.Strain
