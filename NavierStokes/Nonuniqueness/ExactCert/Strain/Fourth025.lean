/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries024
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries025
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries026
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth017

/-!
# The rows 200 to 207 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `200` to `207` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0200` to `fourth0207` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth025_spec` (one example): `fourthTest j` passes for the rows `200` to `207`.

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

/-- The tests of the fourth differences of the row `200` pass on the stored numbers of the
rows `198`, `199`, `200`, `201`, `202`. -/
theorem fourth0200 :
    fourthInner entries0198 entries0199 entries0200 entries0201 entries0202 = true := by
  cega

/-- The tests of the fourth differences of the row `201` pass on the stored numbers of the
rows `199`, `200`, `201`, `202`, `203`. -/
theorem fourth0201 :
    fourthInner entries0199 entries0200 entries0201 entries0202 entries0203 = true := by
  cega

/-- The tests of the fourth differences of the row `202` pass on the stored numbers of the
rows `200`, `201`, `202`, `203`, `204`. -/
theorem fourth0202 :
    fourthInner entries0200 entries0201 entries0202 entries0203 entries0204 = true := by
  cega

/-- The tests of the fourth differences of the row `203` pass on the stored numbers of the
rows `201`, `202`, `203`, `204`, `205`. -/
theorem fourth0203 :
    fourthInner entries0201 entries0202 entries0203 entries0204 entries0205 = true := by
  cega

/-- The tests of the fourth differences of the row `204` pass on the stored numbers of the
rows `202`, `203`, `204`, `205`, `206`. -/
theorem fourth0204 :
    fourthInner entries0202 entries0203 entries0204 entries0205 entries0206 = true := by
  cega

/-- The tests of the fourth differences of the row `205` pass on the stored numbers of the
rows `203`, `204`, `205`, `206`, `207`. -/
theorem fourth0205 :
    fourthInner entries0203 entries0204 entries0205 entries0206 entries0207 = true := by
  cega

/-- The tests of the fourth differences of the row `206` pass on the stored numbers of the
rows `204`, `205`, `206`, `207`, `208`. -/
theorem fourth0206 :
    fourthInner entries0204 entries0205 entries0206 entries0207 entries0208 = true := by
  cega

/-- The tests of the fourth differences of the row `207` pass on the stored numbers of the
rows `205`, `206`, `207`, `208`, `209`. -/
theorem fourth0207 :
    fourthInner entries0205 entries0206 entries0207 entries0208 entries0209 = true := by
  cega

/-- The test `fourthTest j` passes for `200 ≤ j ≤ 207`. -/
theorem fourth025_spec (j : ℕ) (ha : 200 ≤ j) (hb : j ≤ 207) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0198_eq entries0199_eq entries0200_eq entries0201_eq entries0202_eq
      fourth0200
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0199_eq entries0200_eq entries0201_eq entries0202_eq entries0203_eq
      fourth0201
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0200_eq entries0201_eq entries0202_eq entries0203_eq entries0204_eq
      fourth0202
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0201_eq entries0202_eq entries0203_eq entries0204_eq entries0205_eq
      fourth0203
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0202_eq entries0203_eq entries0204_eq entries0205_eq entries0206_eq
      fourth0204
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0203_eq entries0204_eq entries0205_eq entries0206_eq entries0207_eq
      fourth0205
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0204_eq entries0205_eq entries0206_eq entries0207_eq entries0208_eq
      fourth0206
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0205_eq entries0206_eq entries0207_eq entries0208_eq entries0209_eq
      fourth0207

end NavierStokes.Nonuniqueness.Exact.November.Strain
