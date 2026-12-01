/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries129
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries130
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries131
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth122

/-!
# The rows 1040 to 1047 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1040` to `1047` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1040` to `fourth1047` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth130_spec` (one example): `fourthTest j` passes for the rows `1040` to `1047`.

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

/-- The tests of the fourth differences of the row `1040` pass on the stored numbers of the
rows `1038`, `1039`, `1040`, `1041`, `1042`. -/
theorem fourth1040 :
    fourthInner entries1038 entries1039 entries1040 entries1041 entries1042 = true := by
  cega

/-- The tests of the fourth differences of the row `1041` pass on the stored numbers of the
rows `1039`, `1040`, `1041`, `1042`, `1043`. -/
theorem fourth1041 :
    fourthInner entries1039 entries1040 entries1041 entries1042 entries1043 = true := by
  cega

/-- The tests of the fourth differences of the row `1042` pass on the stored numbers of the
rows `1040`, `1041`, `1042`, `1043`, `1044`. -/
theorem fourth1042 :
    fourthInner entries1040 entries1041 entries1042 entries1043 entries1044 = true := by
  cega

/-- The tests of the fourth differences of the row `1043` pass on the stored numbers of the
rows `1041`, `1042`, `1043`, `1044`, `1045`. -/
theorem fourth1043 :
    fourthInner entries1041 entries1042 entries1043 entries1044 entries1045 = true := by
  cega

/-- The tests of the fourth differences of the row `1044` pass on the stored numbers of the
rows `1042`, `1043`, `1044`, `1045`, `1046`. -/
theorem fourth1044 :
    fourthInner entries1042 entries1043 entries1044 entries1045 entries1046 = true := by
  cega

/-- The tests of the fourth differences of the row `1045` pass on the stored numbers of the
rows `1043`, `1044`, `1045`, `1046`, `1047`. -/
theorem fourth1045 :
    fourthInner entries1043 entries1044 entries1045 entries1046 entries1047 = true := by
  cega

/-- The tests of the fourth differences of the row `1046` pass on the stored numbers of the
rows `1044`, `1045`, `1046`, `1047`, `1048`. -/
theorem fourth1046 :
    fourthInner entries1044 entries1045 entries1046 entries1047 entries1048 = true := by
  cega

/-- The tests of the fourth differences of the row `1047` pass on the stored numbers of the
rows `1045`, `1046`, `1047`, `1048`, `1049`. -/
theorem fourth1047 :
    fourthInner entries1045 entries1046 entries1047 entries1048 entries1049 = true := by
  cega

/-- The test `fourthTest j` passes for `1040 ≤ j ≤ 1047`. -/
theorem fourth130_spec (j : ℕ) (ha : 1040 ≤ j) (hb : j ≤ 1047) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1038_eq entries1039_eq entries1040_eq entries1041_eq entries1042_eq
      fourth1040
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1039_eq entries1040_eq entries1041_eq entries1042_eq entries1043_eq
      fourth1041
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1040_eq entries1041_eq entries1042_eq entries1043_eq entries1044_eq
      fourth1042
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1041_eq entries1042_eq entries1043_eq entries1044_eq entries1045_eq
      fourth1043
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1042_eq entries1043_eq entries1044_eq entries1045_eq entries1046_eq
      fourth1044
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1043_eq entries1044_eq entries1045_eq entries1046_eq entries1047_eq
      fourth1045
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1044_eq entries1045_eq entries1046_eq entries1047_eq entries1048_eq
      fourth1046
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1045_eq entries1046_eq entries1047_eq entries1048_eq entries1049_eq
      fourth1047

end NavierStokes.Nonuniqueness.Exact.November.Strain
