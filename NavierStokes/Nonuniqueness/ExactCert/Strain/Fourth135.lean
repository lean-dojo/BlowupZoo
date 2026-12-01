/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries134
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries135
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries136
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth127

/-!
# The rows 1080 to 1087 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1080` to `1087` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1080` to `fourth1087` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth135_spec` (one example): `fourthTest j` passes for the rows `1080` to `1087`.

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

/-- The tests of the fourth differences of the row `1080` pass on the stored numbers of the
rows `1078`, `1079`, `1080`, `1081`, `1082`. -/
theorem fourth1080 :
    fourthInner entries1078 entries1079 entries1080 entries1081 entries1082 = true := by
  cega

/-- The tests of the fourth differences of the row `1081` pass on the stored numbers of the
rows `1079`, `1080`, `1081`, `1082`, `1083`. -/
theorem fourth1081 :
    fourthInner entries1079 entries1080 entries1081 entries1082 entries1083 = true := by
  cega

/-- The tests of the fourth differences of the row `1082` pass on the stored numbers of the
rows `1080`, `1081`, `1082`, `1083`, `1084`. -/
theorem fourth1082 :
    fourthInner entries1080 entries1081 entries1082 entries1083 entries1084 = true := by
  cega

/-- The tests of the fourth differences of the row `1083` pass on the stored numbers of the
rows `1081`, `1082`, `1083`, `1084`, `1085`. -/
theorem fourth1083 :
    fourthInner entries1081 entries1082 entries1083 entries1084 entries1085 = true := by
  cega

/-- The tests of the fourth differences of the row `1084` pass on the stored numbers of the
rows `1082`, `1083`, `1084`, `1085`, `1086`. -/
theorem fourth1084 :
    fourthInner entries1082 entries1083 entries1084 entries1085 entries1086 = true := by
  cega

/-- The tests of the fourth differences of the row `1085` pass on the stored numbers of the
rows `1083`, `1084`, `1085`, `1086`, `1087`. -/
theorem fourth1085 :
    fourthInner entries1083 entries1084 entries1085 entries1086 entries1087 = true := by
  cega

/-- The tests of the fourth differences of the row `1086` pass on the stored numbers of the
rows `1084`, `1085`, `1086`, `1087`, `1088`. -/
theorem fourth1086 :
    fourthInner entries1084 entries1085 entries1086 entries1087 entries1088 = true := by
  cega

/-- The tests of the fourth differences of the row `1087` pass on the stored numbers of the
rows `1085`, `1086`, `1087`, `1088`, `1089`. -/
theorem fourth1087 :
    fourthInner entries1085 entries1086 entries1087 entries1088 entries1089 = true := by
  cega

/-- The test `fourthTest j` passes for `1080 ≤ j ≤ 1087`. -/
theorem fourth135_spec (j : ℕ) (ha : 1080 ≤ j) (hb : j ≤ 1087) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1078_eq entries1079_eq entries1080_eq entries1081_eq entries1082_eq
      fourth1080
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1079_eq entries1080_eq entries1081_eq entries1082_eq entries1083_eq
      fourth1081
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1080_eq entries1081_eq entries1082_eq entries1083_eq entries1084_eq
      fourth1082
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1081_eq entries1082_eq entries1083_eq entries1084_eq entries1085_eq
      fourth1083
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1082_eq entries1083_eq entries1084_eq entries1085_eq entries1086_eq
      fourth1084
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1083_eq entries1084_eq entries1085_eq entries1086_eq entries1087_eq
      fourth1085
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1084_eq entries1085_eq entries1086_eq entries1087_eq entries1088_eq
      fourth1086
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1085_eq entries1086_eq entries1087_eq entries1088_eq entries1089_eq
      fourth1087

end NavierStokes.Nonuniqueness.Exact.November.Strain
