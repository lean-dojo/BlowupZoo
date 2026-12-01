/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries050
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries051
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries052
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth043

/-!
# The rows 408 to 415 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `408` to `415` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0408` to `fourth0415` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth051_spec` (one example): `fourthTest j` passes for the rows `408` to `415`.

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

/-- The tests of the fourth differences of the row `408` pass on the stored numbers of the
rows `406`, `407`, `408`, `409`, `410`. -/
theorem fourth0408 :
    fourthInner entries0406 entries0407 entries0408 entries0409 entries0410 = true := by
  cega

/-- The tests of the fourth differences of the row `409` pass on the stored numbers of the
rows `407`, `408`, `409`, `410`, `411`. -/
theorem fourth0409 :
    fourthInner entries0407 entries0408 entries0409 entries0410 entries0411 = true := by
  cega

/-- The tests of the fourth differences of the row `410` pass on the stored numbers of the
rows `408`, `409`, `410`, `411`, `412`. -/
theorem fourth0410 :
    fourthInner entries0408 entries0409 entries0410 entries0411 entries0412 = true := by
  cega

/-- The tests of the fourth differences of the row `411` pass on the stored numbers of the
rows `409`, `410`, `411`, `412`, `413`. -/
theorem fourth0411 :
    fourthInner entries0409 entries0410 entries0411 entries0412 entries0413 = true := by
  cega

/-- The tests of the fourth differences of the row `412` pass on the stored numbers of the
rows `410`, `411`, `412`, `413`, `414`. -/
theorem fourth0412 :
    fourthInner entries0410 entries0411 entries0412 entries0413 entries0414 = true := by
  cega

/-- The tests of the fourth differences of the row `413` pass on the stored numbers of the
rows `411`, `412`, `413`, `414`, `415`. -/
theorem fourth0413 :
    fourthInner entries0411 entries0412 entries0413 entries0414 entries0415 = true := by
  cega

/-- The tests of the fourth differences of the row `414` pass on the stored numbers of the
rows `412`, `413`, `414`, `415`, `416`. -/
theorem fourth0414 :
    fourthInner entries0412 entries0413 entries0414 entries0415 entries0416 = true := by
  cega

/-- The tests of the fourth differences of the row `415` pass on the stored numbers of the
rows `413`, `414`, `415`, `416`, `417`. -/
theorem fourth0415 :
    fourthInner entries0413 entries0414 entries0415 entries0416 entries0417 = true := by
  cega

/-- The test `fourthTest j` passes for `408 ≤ j ≤ 415`. -/
theorem fourth051_spec (j : ℕ) (ha : 408 ≤ j) (hb : j ≤ 415) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0406_eq entries0407_eq entries0408_eq entries0409_eq entries0410_eq
      fourth0408
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0407_eq entries0408_eq entries0409_eq entries0410_eq entries0411_eq
      fourth0409
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0408_eq entries0409_eq entries0410_eq entries0411_eq entries0412_eq
      fourth0410
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0409_eq entries0410_eq entries0411_eq entries0412_eq entries0413_eq
      fourth0411
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0410_eq entries0411_eq entries0412_eq entries0413_eq entries0414_eq
      fourth0412
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0411_eq entries0412_eq entries0413_eq entries0414_eq entries0415_eq
      fourth0413
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0412_eq entries0413_eq entries0414_eq entries0415_eq entries0416_eq
      fourth0414
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0413_eq entries0414_eq entries0415_eq entries0416_eq entries0417_eq
      fourth0415

end NavierStokes.Nonuniqueness.Exact.November.Strain
