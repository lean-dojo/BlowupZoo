/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries010
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries011
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries012
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth003

/-!
# The rows 88 to 95 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `88` to `95` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0088` to `fourth0095` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth011_spec` (one example): `fourthTest j` passes for the rows `88` to `95`.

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

/-- The tests of the fourth differences of the row `88` pass on the stored numbers of the
rows `86`, `87`, `88`, `89`, `90`. -/
theorem fourth0088 :
    fourthInner entries0086 entries0087 entries0088 entries0089 entries0090 = true := by
  cega

/-- The tests of the fourth differences of the row `89` pass on the stored numbers of the
rows `87`, `88`, `89`, `90`, `91`. -/
theorem fourth0089 :
    fourthInner entries0087 entries0088 entries0089 entries0090 entries0091 = true := by
  cega

/-- The tests of the fourth differences of the row `90` pass on the stored numbers of the
rows `88`, `89`, `90`, `91`, `92`. -/
theorem fourth0090 :
    fourthInner entries0088 entries0089 entries0090 entries0091 entries0092 = true := by
  cega

/-- The tests of the fourth differences of the row `91` pass on the stored numbers of the
rows `89`, `90`, `91`, `92`, `93`. -/
theorem fourth0091 :
    fourthInner entries0089 entries0090 entries0091 entries0092 entries0093 = true := by
  cega

/-- The tests of the fourth differences of the row `92` pass on the stored numbers of the
rows `90`, `91`, `92`, `93`, `94`. -/
theorem fourth0092 :
    fourthInner entries0090 entries0091 entries0092 entries0093 entries0094 = true := by
  cega

/-- The tests of the fourth differences of the row `93` pass on the stored numbers of the
rows `91`, `92`, `93`, `94`, `95`. -/
theorem fourth0093 :
    fourthInner entries0091 entries0092 entries0093 entries0094 entries0095 = true := by
  cega

/-- The tests of the fourth differences of the row `94` pass on the stored numbers of the
rows `92`, `93`, `94`, `95`, `96`. -/
theorem fourth0094 :
    fourthInner entries0092 entries0093 entries0094 entries0095 entries0096 = true := by
  cega

/-- The tests of the fourth differences of the row `95` pass on the stored numbers of the
rows `93`, `94`, `95`, `96`, `97`. -/
theorem fourth0095 :
    fourthInner entries0093 entries0094 entries0095 entries0096 entries0097 = true := by
  cega

/-- The test `fourthTest j` passes for `88 ≤ j ≤ 95`. -/
theorem fourth011_spec (j : ℕ) (ha : 88 ≤ j) (hb : j ≤ 95) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0086_eq entries0087_eq entries0088_eq entries0089_eq entries0090_eq
      fourth0088
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0087_eq entries0088_eq entries0089_eq entries0090_eq entries0091_eq
      fourth0089
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0088_eq entries0089_eq entries0090_eq entries0091_eq entries0092_eq
      fourth0090
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0089_eq entries0090_eq entries0091_eq entries0092_eq entries0093_eq
      fourth0091
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0090_eq entries0091_eq entries0092_eq entries0093_eq entries0094_eq
      fourth0092
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0091_eq entries0092_eq entries0093_eq entries0094_eq entries0095_eq
      fourth0093
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0092_eq entries0093_eq entries0094_eq entries0095_eq entries0096_eq
      fourth0094
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0093_eq entries0094_eq entries0095_eq entries0096_eq entries0097_eq
      fourth0095

end NavierStokes.Nonuniqueness.Exact.November.Strain
