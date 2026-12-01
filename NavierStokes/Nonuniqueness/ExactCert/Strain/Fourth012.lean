/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries011
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries012
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries013
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth004

/-!
# The rows 96 to 103 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `96` to `103` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0096` to `fourth0103` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth012_spec` (one example): `fourthTest j` passes for the rows `96` to `103`.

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

/-- The tests of the fourth differences of the row `96` pass on the stored numbers of the
rows `94`, `95`, `96`, `97`, `98`. -/
theorem fourth0096 :
    fourthInner entries0094 entries0095 entries0096 entries0097 entries0098 = true := by
  cega

/-- The tests of the fourth differences of the row `97` pass on the stored numbers of the
rows `95`, `96`, `97`, `98`, `99`. -/
theorem fourth0097 :
    fourthInner entries0095 entries0096 entries0097 entries0098 entries0099 = true := by
  cega

/-- The tests of the fourth differences of the row `98` pass on the stored numbers of the
rows `96`, `97`, `98`, `99`, `100`. -/
theorem fourth0098 :
    fourthInner entries0096 entries0097 entries0098 entries0099 entries0100 = true := by
  cega

/-- The tests of the fourth differences of the row `99` pass on the stored numbers of the
rows `97`, `98`, `99`, `100`, `101`. -/
theorem fourth0099 :
    fourthInner entries0097 entries0098 entries0099 entries0100 entries0101 = true := by
  cega

/-- The tests of the fourth differences of the row `100` pass on the stored numbers of the
rows `98`, `99`, `100`, `101`, `102`. -/
theorem fourth0100 :
    fourthInner entries0098 entries0099 entries0100 entries0101 entries0102 = true := by
  cega

/-- The tests of the fourth differences of the row `101` pass on the stored numbers of the
rows `99`, `100`, `101`, `102`, `103`. -/
theorem fourth0101 :
    fourthInner entries0099 entries0100 entries0101 entries0102 entries0103 = true := by
  cega

/-- The tests of the fourth differences of the row `102` pass on the stored numbers of the
rows `100`, `101`, `102`, `103`, `104`. -/
theorem fourth0102 :
    fourthInner entries0100 entries0101 entries0102 entries0103 entries0104 = true := by
  cega

/-- The tests of the fourth differences of the row `103` pass on the stored numbers of the
rows `101`, `102`, `103`, `104`, `105`. -/
theorem fourth0103 :
    fourthInner entries0101 entries0102 entries0103 entries0104 entries0105 = true := by
  cega

/-- The test `fourthTest j` passes for `96 ≤ j ≤ 103`. -/
theorem fourth012_spec (j : ℕ) (ha : 96 ≤ j) (hb : j ≤ 103) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0094_eq entries0095_eq entries0096_eq entries0097_eq entries0098_eq
      fourth0096
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0095_eq entries0096_eq entries0097_eq entries0098_eq entries0099_eq
      fourth0097
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0096_eq entries0097_eq entries0098_eq entries0099_eq entries0100_eq
      fourth0098
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0097_eq entries0098_eq entries0099_eq entries0100_eq entries0101_eq
      fourth0099
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0098_eq entries0099_eq entries0100_eq entries0101_eq entries0102_eq
      fourth0100
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0099_eq entries0100_eq entries0101_eq entries0102_eq entries0103_eq
      fourth0101
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0100_eq entries0101_eq entries0102_eq entries0103_eq entries0104_eq
      fourth0102
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0101_eq entries0102_eq entries0103_eq entries0104_eq entries0105_eq
      fourth0103

end NavierStokes.Nonuniqueness.Exact.November.Strain
