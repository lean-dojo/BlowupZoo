/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries141
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries142
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries143
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth134

/-!
# The rows 1136 to 1143 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1136` to `1143` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1136` to `fourth1143` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth142_spec` (one example): `fourthTest j` passes for the rows `1136` to `1143`.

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

/-- The tests of the fourth differences of the row `1136` pass on the stored numbers of the
rows `1134`, `1135`, `1136`, `1137`, `1138`. -/
theorem fourth1136 :
    fourthInner entries1134 entries1135 entries1136 entries1137 entries1138 = true := by
  cega

/-- The tests of the fourth differences of the row `1137` pass on the stored numbers of the
rows `1135`, `1136`, `1137`, `1138`, `1139`. -/
theorem fourth1137 :
    fourthInner entries1135 entries1136 entries1137 entries1138 entries1139 = true := by
  cega

/-- The tests of the fourth differences of the row `1138` pass on the stored numbers of the
rows `1136`, `1137`, `1138`, `1139`, `1140`. -/
theorem fourth1138 :
    fourthInner entries1136 entries1137 entries1138 entries1139 entries1140 = true := by
  cega

/-- The tests of the fourth differences of the row `1139` pass on the stored numbers of the
rows `1137`, `1138`, `1139`, `1140`, `1141`. -/
theorem fourth1139 :
    fourthInner entries1137 entries1138 entries1139 entries1140 entries1141 = true := by
  cega

/-- The tests of the fourth differences of the row `1140` pass on the stored numbers of the
rows `1138`, `1139`, `1140`, `1141`, `1142`. -/
theorem fourth1140 :
    fourthInner entries1138 entries1139 entries1140 entries1141 entries1142 = true := by
  cega

/-- The tests of the fourth differences of the row `1141` pass on the stored numbers of the
rows `1139`, `1140`, `1141`, `1142`, `1143`. -/
theorem fourth1141 :
    fourthInner entries1139 entries1140 entries1141 entries1142 entries1143 = true := by
  cega

/-- The tests of the fourth differences of the row `1142` pass on the stored numbers of the
rows `1140`, `1141`, `1142`, `1143`, `1144`. -/
theorem fourth1142 :
    fourthInner entries1140 entries1141 entries1142 entries1143 entries1144 = true := by
  cega

/-- The tests of the fourth differences of the row `1143` pass on the stored numbers of the
rows `1141`, `1142`, `1143`, `1144`, `1145`. -/
theorem fourth1143 :
    fourthInner entries1141 entries1142 entries1143 entries1144 entries1145 = true := by
  cega

/-- The test `fourthTest j` passes for `1136 ≤ j ≤ 1143`. -/
theorem fourth142_spec (j : ℕ) (ha : 1136 ≤ j) (hb : j ≤ 1143) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1134_eq entries1135_eq entries1136_eq entries1137_eq entries1138_eq
      fourth1136
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1135_eq entries1136_eq entries1137_eq entries1138_eq entries1139_eq
      fourth1137
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1136_eq entries1137_eq entries1138_eq entries1139_eq entries1140_eq
      fourth1138
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1137_eq entries1138_eq entries1139_eq entries1140_eq entries1141_eq
      fourth1139
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1138_eq entries1139_eq entries1140_eq entries1141_eq entries1142_eq
      fourth1140
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1139_eq entries1140_eq entries1141_eq entries1142_eq entries1143_eq
      fourth1141
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1140_eq entries1141_eq entries1142_eq entries1143_eq entries1144_eq
      fourth1142
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1141_eq entries1142_eq entries1143_eq entries1144_eq entries1145_eq
      fourth1143

end NavierStokes.Nonuniqueness.Exact.November.Strain
