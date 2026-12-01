/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries057
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries058
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries059
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth050

/-!
# The rows 464 to 471 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `464` to `471` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0464` to `fourth0471` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth058_spec` (one example): `fourthTest j` passes for the rows `464` to `471`.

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

/-- The tests of the fourth differences of the row `464` pass on the stored numbers of the
rows `462`, `463`, `464`, `465`, `466`. -/
theorem fourth0464 :
    fourthInner entries0462 entries0463 entries0464 entries0465 entries0466 = true := by
  cega

/-- The tests of the fourth differences of the row `465` pass on the stored numbers of the
rows `463`, `464`, `465`, `466`, `467`. -/
theorem fourth0465 :
    fourthInner entries0463 entries0464 entries0465 entries0466 entries0467 = true := by
  cega

/-- The tests of the fourth differences of the row `466` pass on the stored numbers of the
rows `464`, `465`, `466`, `467`, `468`. -/
theorem fourth0466 :
    fourthInner entries0464 entries0465 entries0466 entries0467 entries0468 = true := by
  cega

/-- The tests of the fourth differences of the row `467` pass on the stored numbers of the
rows `465`, `466`, `467`, `468`, `469`. -/
theorem fourth0467 :
    fourthInner entries0465 entries0466 entries0467 entries0468 entries0469 = true := by
  cega

/-- The tests of the fourth differences of the row `468` pass on the stored numbers of the
rows `466`, `467`, `468`, `469`, `470`. -/
theorem fourth0468 :
    fourthInner entries0466 entries0467 entries0468 entries0469 entries0470 = true := by
  cega

/-- The tests of the fourth differences of the row `469` pass on the stored numbers of the
rows `467`, `468`, `469`, `470`, `471`. -/
theorem fourth0469 :
    fourthInner entries0467 entries0468 entries0469 entries0470 entries0471 = true := by
  cega

/-- The tests of the fourth differences of the row `470` pass on the stored numbers of the
rows `468`, `469`, `470`, `471`, `472`. -/
theorem fourth0470 :
    fourthInner entries0468 entries0469 entries0470 entries0471 entries0472 = true := by
  cega

/-- The tests of the fourth differences of the row `471` pass on the stored numbers of the
rows `469`, `470`, `471`, `472`, `473`. -/
theorem fourth0471 :
    fourthInner entries0469 entries0470 entries0471 entries0472 entries0473 = true := by
  cega

/-- The test `fourthTest j` passes for `464 ≤ j ≤ 471`. -/
theorem fourth058_spec (j : ℕ) (ha : 464 ≤ j) (hb : j ≤ 471) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0462_eq entries0463_eq entries0464_eq entries0465_eq entries0466_eq
      fourth0464
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0463_eq entries0464_eq entries0465_eq entries0466_eq entries0467_eq
      fourth0465
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0464_eq entries0465_eq entries0466_eq entries0467_eq entries0468_eq
      fourth0466
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0465_eq entries0466_eq entries0467_eq entries0468_eq entries0469_eq
      fourth0467
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0466_eq entries0467_eq entries0468_eq entries0469_eq entries0470_eq
      fourth0468
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0467_eq entries0468_eq entries0469_eq entries0470_eq entries0471_eq
      fourth0469
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0468_eq entries0469_eq entries0470_eq entries0471_eq entries0472_eq
      fourth0470
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0469_eq entries0470_eq entries0471_eq entries0472_eq entries0473_eq
      fourth0471

end NavierStokes.Nonuniqueness.Exact.November.Strain
