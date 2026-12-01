/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries136
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries137
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries138
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth129

/-!
# The rows 1096 to 1103 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1096` to `1103` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1096` to `fourth1103` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth137_spec` (one example): `fourthTest j` passes for the rows `1096` to `1103`.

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

/-- The tests of the fourth differences of the row `1096` pass on the stored numbers of the
rows `1094`, `1095`, `1096`, `1097`, `1098`. -/
theorem fourth1096 :
    fourthInner entries1094 entries1095 entries1096 entries1097 entries1098 = true := by
  cega

/-- The tests of the fourth differences of the row `1097` pass on the stored numbers of the
rows `1095`, `1096`, `1097`, `1098`, `1099`. -/
theorem fourth1097 :
    fourthInner entries1095 entries1096 entries1097 entries1098 entries1099 = true := by
  cega

/-- The tests of the fourth differences of the row `1098` pass on the stored numbers of the
rows `1096`, `1097`, `1098`, `1099`, `1100`. -/
theorem fourth1098 :
    fourthInner entries1096 entries1097 entries1098 entries1099 entries1100 = true := by
  cega

/-- The tests of the fourth differences of the row `1099` pass on the stored numbers of the
rows `1097`, `1098`, `1099`, `1100`, `1101`. -/
theorem fourth1099 :
    fourthInner entries1097 entries1098 entries1099 entries1100 entries1101 = true := by
  cega

/-- The tests of the fourth differences of the row `1100` pass on the stored numbers of the
rows `1098`, `1099`, `1100`, `1101`, `1102`. -/
theorem fourth1100 :
    fourthInner entries1098 entries1099 entries1100 entries1101 entries1102 = true := by
  cega

/-- The tests of the fourth differences of the row `1101` pass on the stored numbers of the
rows `1099`, `1100`, `1101`, `1102`, `1103`. -/
theorem fourth1101 :
    fourthInner entries1099 entries1100 entries1101 entries1102 entries1103 = true := by
  cega

/-- The tests of the fourth differences of the row `1102` pass on the stored numbers of the
rows `1100`, `1101`, `1102`, `1103`, `1104`. -/
theorem fourth1102 :
    fourthInner entries1100 entries1101 entries1102 entries1103 entries1104 = true := by
  cega

/-- The tests of the fourth differences of the row `1103` pass on the stored numbers of the
rows `1101`, `1102`, `1103`, `1104`, `1105`. -/
theorem fourth1103 :
    fourthInner entries1101 entries1102 entries1103 entries1104 entries1105 = true := by
  cega

/-- The test `fourthTest j` passes for `1096 ≤ j ≤ 1103`. -/
theorem fourth137_spec (j : ℕ) (ha : 1096 ≤ j) (hb : j ≤ 1103) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1094_eq entries1095_eq entries1096_eq entries1097_eq entries1098_eq
      fourth1096
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1095_eq entries1096_eq entries1097_eq entries1098_eq entries1099_eq
      fourth1097
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1096_eq entries1097_eq entries1098_eq entries1099_eq entries1100_eq
      fourth1098
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1097_eq entries1098_eq entries1099_eq entries1100_eq entries1101_eq
      fourth1099
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1098_eq entries1099_eq entries1100_eq entries1101_eq entries1102_eq
      fourth1100
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1099_eq entries1100_eq entries1101_eq entries1102_eq entries1103_eq
      fourth1101
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1100_eq entries1101_eq entries1102_eq entries1103_eq entries1104_eq
      fourth1102
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1101_eq entries1102_eq entries1103_eq entries1104_eq entries1105_eq
      fourth1103

end NavierStokes.Nonuniqueness.Exact.November.Strain
