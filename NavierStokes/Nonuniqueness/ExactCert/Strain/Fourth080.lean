/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries079
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries080
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries081
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth072

/-!
# The rows 640 to 647 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `640` to `647` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0640` to `fourth0647` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth080_spec` (one example): `fourthTest j` passes for the rows `640` to `647`.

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

/-- The tests of the fourth differences of the row `640` pass on the stored numbers of the
rows `638`, `639`, `640`, `641`, `642`. -/
theorem fourth0640 :
    fourthInner entries0638 entries0639 entries0640 entries0641 entries0642 = true := by
  cega

/-- The tests of the fourth differences of the row `641` pass on the stored numbers of the
rows `639`, `640`, `641`, `642`, `643`. -/
theorem fourth0641 :
    fourthInner entries0639 entries0640 entries0641 entries0642 entries0643 = true := by
  cega

/-- The tests of the fourth differences of the row `642` pass on the stored numbers of the
rows `640`, `641`, `642`, `643`, `644`. -/
theorem fourth0642 :
    fourthInner entries0640 entries0641 entries0642 entries0643 entries0644 = true := by
  cega

/-- The tests of the fourth differences of the row `643` pass on the stored numbers of the
rows `641`, `642`, `643`, `644`, `645`. -/
theorem fourth0643 :
    fourthInner entries0641 entries0642 entries0643 entries0644 entries0645 = true := by
  cega

/-- The tests of the fourth differences of the row `644` pass on the stored numbers of the
rows `642`, `643`, `644`, `645`, `646`. -/
theorem fourth0644 :
    fourthInner entries0642 entries0643 entries0644 entries0645 entries0646 = true := by
  cega

/-- The tests of the fourth differences of the row `645` pass on the stored numbers of the
rows `643`, `644`, `645`, `646`, `647`. -/
theorem fourth0645 :
    fourthInner entries0643 entries0644 entries0645 entries0646 entries0647 = true := by
  cega

/-- The tests of the fourth differences of the row `646` pass on the stored numbers of the
rows `644`, `645`, `646`, `647`, `648`. -/
theorem fourth0646 :
    fourthInner entries0644 entries0645 entries0646 entries0647 entries0648 = true := by
  cega

/-- The tests of the fourth differences of the row `647` pass on the stored numbers of the
rows `645`, `646`, `647`, `648`, `649`. -/
theorem fourth0647 :
    fourthInner entries0645 entries0646 entries0647 entries0648 entries0649 = true := by
  cega

/-- The test `fourthTest j` passes for `640 ≤ j ≤ 647`. -/
theorem fourth080_spec (j : ℕ) (ha : 640 ≤ j) (hb : j ≤ 647) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0638_eq entries0639_eq entries0640_eq entries0641_eq entries0642_eq
      fourth0640
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0639_eq entries0640_eq entries0641_eq entries0642_eq entries0643_eq
      fourth0641
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0640_eq entries0641_eq entries0642_eq entries0643_eq entries0644_eq
      fourth0642
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0641_eq entries0642_eq entries0643_eq entries0644_eq entries0645_eq
      fourth0643
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0642_eq entries0643_eq entries0644_eq entries0645_eq entries0646_eq
      fourth0644
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0643_eq entries0644_eq entries0645_eq entries0646_eq entries0647_eq
      fourth0645
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0644_eq entries0645_eq entries0646_eq entries0647_eq entries0648_eq
      fourth0646
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0645_eq entries0646_eq entries0647_eq entries0648_eq entries0649_eq
      fourth0647

end NavierStokes.Nonuniqueness.Exact.November.Strain
