/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries058
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries059
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries060
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth051

/-!
# The rows 472 to 479 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `472` to `479` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0472` to `fourth0479` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth059_spec` (one example): `fourthTest j` passes for the rows `472` to `479`.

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

/-- The tests of the fourth differences of the row `472` pass on the stored numbers of the
rows `470`, `471`, `472`, `473`, `474`. -/
theorem fourth0472 :
    fourthInner entries0470 entries0471 entries0472 entries0473 entries0474 = true := by
  cega

/-- The tests of the fourth differences of the row `473` pass on the stored numbers of the
rows `471`, `472`, `473`, `474`, `475`. -/
theorem fourth0473 :
    fourthInner entries0471 entries0472 entries0473 entries0474 entries0475 = true := by
  cega

/-- The tests of the fourth differences of the row `474` pass on the stored numbers of the
rows `472`, `473`, `474`, `475`, `476`. -/
theorem fourth0474 :
    fourthInner entries0472 entries0473 entries0474 entries0475 entries0476 = true := by
  cega

/-- The tests of the fourth differences of the row `475` pass on the stored numbers of the
rows `473`, `474`, `475`, `476`, `477`. -/
theorem fourth0475 :
    fourthInner entries0473 entries0474 entries0475 entries0476 entries0477 = true := by
  cega

/-- The tests of the fourth differences of the row `476` pass on the stored numbers of the
rows `474`, `475`, `476`, `477`, `478`. -/
theorem fourth0476 :
    fourthInner entries0474 entries0475 entries0476 entries0477 entries0478 = true := by
  cega

/-- The tests of the fourth differences of the row `477` pass on the stored numbers of the
rows `475`, `476`, `477`, `478`, `479`. -/
theorem fourth0477 :
    fourthInner entries0475 entries0476 entries0477 entries0478 entries0479 = true := by
  cega

/-- The tests of the fourth differences of the row `478` pass on the stored numbers of the
rows `476`, `477`, `478`, `479`, `480`. -/
theorem fourth0478 :
    fourthInner entries0476 entries0477 entries0478 entries0479 entries0480 = true := by
  cega

/-- The tests of the fourth differences of the row `479` pass on the stored numbers of the
rows `477`, `478`, `479`, `480`, `481`. -/
theorem fourth0479 :
    fourthInner entries0477 entries0478 entries0479 entries0480 entries0481 = true := by
  cega

/-- The test `fourthTest j` passes for `472 ≤ j ≤ 479`. -/
theorem fourth059_spec (j : ℕ) (ha : 472 ≤ j) (hb : j ≤ 479) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0470_eq entries0471_eq entries0472_eq entries0473_eq entries0474_eq
      fourth0472
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0471_eq entries0472_eq entries0473_eq entries0474_eq entries0475_eq
      fourth0473
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0472_eq entries0473_eq entries0474_eq entries0475_eq entries0476_eq
      fourth0474
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0473_eq entries0474_eq entries0475_eq entries0476_eq entries0477_eq
      fourth0475
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0474_eq entries0475_eq entries0476_eq entries0477_eq entries0478_eq
      fourth0476
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0475_eq entries0476_eq entries0477_eq entries0478_eq entries0479_eq
      fourth0477
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0476_eq entries0477_eq entries0478_eq entries0479_eq entries0480_eq
      fourth0478
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0477_eq entries0478_eq entries0479_eq entries0480_eq entries0481_eq
      fourth0479

end NavierStokes.Nonuniqueness.Exact.November.Strain
