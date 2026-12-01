/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries037
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries038
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries039
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth030

/-!
# The rows 304 to 311 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `304` to `311` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0304` to `fourth0311` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth038_spec` (one example): `fourthTest j` passes for the rows `304` to `311`.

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

/-- The tests of the fourth differences of the row `304` pass on the stored numbers of the
rows `302`, `303`, `304`, `305`, `306`. -/
theorem fourth0304 :
    fourthInner entries0302 entries0303 entries0304 entries0305 entries0306 = true := by
  cega

/-- The tests of the fourth differences of the row `305` pass on the stored numbers of the
rows `303`, `304`, `305`, `306`, `307`. -/
theorem fourth0305 :
    fourthInner entries0303 entries0304 entries0305 entries0306 entries0307 = true := by
  cega

/-- The tests of the fourth differences of the row `306` pass on the stored numbers of the
rows `304`, `305`, `306`, `307`, `308`. -/
theorem fourth0306 :
    fourthInner entries0304 entries0305 entries0306 entries0307 entries0308 = true := by
  cega

/-- The tests of the fourth differences of the row `307` pass on the stored numbers of the
rows `305`, `306`, `307`, `308`, `309`. -/
theorem fourth0307 :
    fourthInner entries0305 entries0306 entries0307 entries0308 entries0309 = true := by
  cega

/-- The tests of the fourth differences of the row `308` pass on the stored numbers of the
rows `306`, `307`, `308`, `309`, `310`. -/
theorem fourth0308 :
    fourthInner entries0306 entries0307 entries0308 entries0309 entries0310 = true := by
  cega

/-- The tests of the fourth differences of the row `309` pass on the stored numbers of the
rows `307`, `308`, `309`, `310`, `311`. -/
theorem fourth0309 :
    fourthInner entries0307 entries0308 entries0309 entries0310 entries0311 = true := by
  cega

/-- The tests of the fourth differences of the row `310` pass on the stored numbers of the
rows `308`, `309`, `310`, `311`, `312`. -/
theorem fourth0310 :
    fourthInner entries0308 entries0309 entries0310 entries0311 entries0312 = true := by
  cega

/-- The tests of the fourth differences of the row `311` pass on the stored numbers of the
rows `309`, `310`, `311`, `312`, `313`. -/
theorem fourth0311 :
    fourthInner entries0309 entries0310 entries0311 entries0312 entries0313 = true := by
  cega

/-- The test `fourthTest j` passes for `304 ≤ j ≤ 311`. -/
theorem fourth038_spec (j : ℕ) (ha : 304 ≤ j) (hb : j ≤ 311) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0302_eq entries0303_eq entries0304_eq entries0305_eq entries0306_eq
      fourth0304
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0303_eq entries0304_eq entries0305_eq entries0306_eq entries0307_eq
      fourth0305
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0304_eq entries0305_eq entries0306_eq entries0307_eq entries0308_eq
      fourth0306
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0305_eq entries0306_eq entries0307_eq entries0308_eq entries0309_eq
      fourth0307
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0306_eq entries0307_eq entries0308_eq entries0309_eq entries0310_eq
      fourth0308
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0307_eq entries0308_eq entries0309_eq entries0310_eq entries0311_eq
      fourth0309
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0308_eq entries0309_eq entries0310_eq entries0311_eq entries0312_eq
      fourth0310
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0309_eq entries0310_eq entries0311_eq entries0312_eq entries0313_eq
      fourth0311

end NavierStokes.Nonuniqueness.Exact.November.Strain
