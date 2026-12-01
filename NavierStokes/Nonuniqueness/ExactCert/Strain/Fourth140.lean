/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries139
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries140
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries141
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth132

/-!
# The rows 1120 to 1127 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1120` to `1127` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1120` to `fourth1127` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth140_spec` (one example): `fourthTest j` passes for the rows `1120` to `1127`.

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

/-- The tests of the fourth differences of the row `1120` pass on the stored numbers of the
rows `1118`, `1119`, `1120`, `1121`, `1122`. -/
theorem fourth1120 :
    fourthInner entries1118 entries1119 entries1120 entries1121 entries1122 = true := by
  cega

/-- The tests of the fourth differences of the row `1121` pass on the stored numbers of the
rows `1119`, `1120`, `1121`, `1122`, `1123`. -/
theorem fourth1121 :
    fourthInner entries1119 entries1120 entries1121 entries1122 entries1123 = true := by
  cega

/-- The tests of the fourth differences of the row `1122` pass on the stored numbers of the
rows `1120`, `1121`, `1122`, `1123`, `1124`. -/
theorem fourth1122 :
    fourthInner entries1120 entries1121 entries1122 entries1123 entries1124 = true := by
  cega

/-- The tests of the fourth differences of the row `1123` pass on the stored numbers of the
rows `1121`, `1122`, `1123`, `1124`, `1125`. -/
theorem fourth1123 :
    fourthInner entries1121 entries1122 entries1123 entries1124 entries1125 = true := by
  cega

/-- The tests of the fourth differences of the row `1124` pass on the stored numbers of the
rows `1122`, `1123`, `1124`, `1125`, `1126`. -/
theorem fourth1124 :
    fourthInner entries1122 entries1123 entries1124 entries1125 entries1126 = true := by
  cega

/-- The tests of the fourth differences of the row `1125` pass on the stored numbers of the
rows `1123`, `1124`, `1125`, `1126`, `1127`. -/
theorem fourth1125 :
    fourthInner entries1123 entries1124 entries1125 entries1126 entries1127 = true := by
  cega

/-- The tests of the fourth differences of the row `1126` pass on the stored numbers of the
rows `1124`, `1125`, `1126`, `1127`, `1128`. -/
theorem fourth1126 :
    fourthInner entries1124 entries1125 entries1126 entries1127 entries1128 = true := by
  cega

/-- The tests of the fourth differences of the row `1127` pass on the stored numbers of the
rows `1125`, `1126`, `1127`, `1128`, `1129`. -/
theorem fourth1127 :
    fourthInner entries1125 entries1126 entries1127 entries1128 entries1129 = true := by
  cega

/-- The test `fourthTest j` passes for `1120 ≤ j ≤ 1127`. -/
theorem fourth140_spec (j : ℕ) (ha : 1120 ≤ j) (hb : j ≤ 1127) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1118_eq entries1119_eq entries1120_eq entries1121_eq entries1122_eq
      fourth1120
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1119_eq entries1120_eq entries1121_eq entries1122_eq entries1123_eq
      fourth1121
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1120_eq entries1121_eq entries1122_eq entries1123_eq entries1124_eq
      fourth1122
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1121_eq entries1122_eq entries1123_eq entries1124_eq entries1125_eq
      fourth1123
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1122_eq entries1123_eq entries1124_eq entries1125_eq entries1126_eq
      fourth1124
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1123_eq entries1124_eq entries1125_eq entries1126_eq entries1127_eq
      fourth1125
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1124_eq entries1125_eq entries1126_eq entries1127_eq entries1128_eq
      fourth1126
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1125_eq entries1126_eq entries1127_eq entries1128_eq entries1129_eq
      fourth1127

end NavierStokes.Nonuniqueness.Exact.November.Strain
