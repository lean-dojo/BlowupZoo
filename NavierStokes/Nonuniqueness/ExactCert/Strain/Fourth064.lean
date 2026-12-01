/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries063
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries064
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries065
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth056

/-!
# The rows 512 to 519 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `512` to `519` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0512` to `fourth0519` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth064_spec` (one example): `fourthTest j` passes for the rows `512` to `519`.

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

/-- The tests of the fourth differences of the row `512` pass on the stored numbers of the
rows `510`, `511`, `512`, `513`, `514`. -/
theorem fourth0512 :
    fourthInner entries0510 entries0511 entries0512 entries0513 entries0514 = true := by
  cega

/-- The tests of the fourth differences of the row `513` pass on the stored numbers of the
rows `511`, `512`, `513`, `514`, `515`. -/
theorem fourth0513 :
    fourthInner entries0511 entries0512 entries0513 entries0514 entries0515 = true := by
  cega

/-- The tests of the fourth differences of the row `514` pass on the stored numbers of the
rows `512`, `513`, `514`, `515`, `516`. -/
theorem fourth0514 :
    fourthInner entries0512 entries0513 entries0514 entries0515 entries0516 = true := by
  cega

/-- The tests of the fourth differences of the row `515` pass on the stored numbers of the
rows `513`, `514`, `515`, `516`, `517`. -/
theorem fourth0515 :
    fourthInner entries0513 entries0514 entries0515 entries0516 entries0517 = true := by
  cega

/-- The tests of the fourth differences of the row `516` pass on the stored numbers of the
rows `514`, `515`, `516`, `517`, `518`. -/
theorem fourth0516 :
    fourthInner entries0514 entries0515 entries0516 entries0517 entries0518 = true := by
  cega

/-- The tests of the fourth differences of the row `517` pass on the stored numbers of the
rows `515`, `516`, `517`, `518`, `519`. -/
theorem fourth0517 :
    fourthInner entries0515 entries0516 entries0517 entries0518 entries0519 = true := by
  cega

/-- The tests of the fourth differences of the row `518` pass on the stored numbers of the
rows `516`, `517`, `518`, `519`, `520`. -/
theorem fourth0518 :
    fourthInner entries0516 entries0517 entries0518 entries0519 entries0520 = true := by
  cega

/-- The tests of the fourth differences of the row `519` pass on the stored numbers of the
rows `517`, `518`, `519`, `520`, `521`. -/
theorem fourth0519 :
    fourthInner entries0517 entries0518 entries0519 entries0520 entries0521 = true := by
  cega

/-- The test `fourthTest j` passes for `512 ≤ j ≤ 519`. -/
theorem fourth064_spec (j : ℕ) (ha : 512 ≤ j) (hb : j ≤ 519) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0510_eq entries0511_eq entries0512_eq entries0513_eq entries0514_eq
      fourth0512
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0511_eq entries0512_eq entries0513_eq entries0514_eq entries0515_eq
      fourth0513
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0512_eq entries0513_eq entries0514_eq entries0515_eq entries0516_eq
      fourth0514
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0513_eq entries0514_eq entries0515_eq entries0516_eq entries0517_eq
      fourth0515
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0514_eq entries0515_eq entries0516_eq entries0517_eq entries0518_eq
      fourth0516
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0515_eq entries0516_eq entries0517_eq entries0518_eq entries0519_eq
      fourth0517
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0516_eq entries0517_eq entries0518_eq entries0519_eq entries0520_eq
      fourth0518
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0517_eq entries0518_eq entries0519_eq entries0520_eq entries0521_eq
      fourth0519

end NavierStokes.Nonuniqueness.Exact.November.Strain
