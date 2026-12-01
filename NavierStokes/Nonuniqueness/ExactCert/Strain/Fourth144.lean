/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries143
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries144
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries145
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth136

/-!
# The rows 1152 to 1159 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1152` to `1159` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1152` to `fourth1159` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth144_spec` (one example): `fourthTest j` passes for the rows `1152` to `1159`.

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

/-- The tests of the fourth differences of the row `1152` pass on the stored numbers of the
rows `1150`, `1151`, `1152`, `1153`, `1154`. -/
theorem fourth1152 :
    fourthInner entries1150 entries1151 entries1152 entries1153 entries1154 = true := by
  cega

/-- The tests of the fourth differences of the row `1153` pass on the stored numbers of the
rows `1151`, `1152`, `1153`, `1154`, `1155`. -/
theorem fourth1153 :
    fourthInner entries1151 entries1152 entries1153 entries1154 entries1155 = true := by
  cega

/-- The tests of the fourth differences of the row `1154` pass on the stored numbers of the
rows `1152`, `1153`, `1154`, `1155`, `1156`. -/
theorem fourth1154 :
    fourthInner entries1152 entries1153 entries1154 entries1155 entries1156 = true := by
  cega

/-- The tests of the fourth differences of the row `1155` pass on the stored numbers of the
rows `1153`, `1154`, `1155`, `1156`, `1157`. -/
theorem fourth1155 :
    fourthInner entries1153 entries1154 entries1155 entries1156 entries1157 = true := by
  cega

/-- The tests of the fourth differences of the row `1156` pass on the stored numbers of the
rows `1154`, `1155`, `1156`, `1157`, `1158`. -/
theorem fourth1156 :
    fourthInner entries1154 entries1155 entries1156 entries1157 entries1158 = true := by
  cega

/-- The tests of the fourth differences of the row `1157` pass on the stored numbers of the
rows `1155`, `1156`, `1157`, `1158`, `1159`. -/
theorem fourth1157 :
    fourthInner entries1155 entries1156 entries1157 entries1158 entries1159 = true := by
  cega

/-- The tests of the fourth differences of the row `1158` pass on the stored numbers of the
rows `1156`, `1157`, `1158`, `1159`, `1160`. -/
theorem fourth1158 :
    fourthInner entries1156 entries1157 entries1158 entries1159 entries1160 = true := by
  cega

/-- The tests of the fourth differences of the row `1159` pass on the stored numbers of the
rows `1157`, `1158`, `1159`, `1160`, `1161`. -/
theorem fourth1159 :
    fourthInner entries1157 entries1158 entries1159 entries1160 entries1161 = true := by
  cega

/-- The test `fourthTest j` passes for `1152 ≤ j ≤ 1159`. -/
theorem fourth144_spec (j : ℕ) (ha : 1152 ≤ j) (hb : j ≤ 1159) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1150_eq entries1151_eq entries1152_eq entries1153_eq entries1154_eq
      fourth1152
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1151_eq entries1152_eq entries1153_eq entries1154_eq entries1155_eq
      fourth1153
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1152_eq entries1153_eq entries1154_eq entries1155_eq entries1156_eq
      fourth1154
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1153_eq entries1154_eq entries1155_eq entries1156_eq entries1157_eq
      fourth1155
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1154_eq entries1155_eq entries1156_eq entries1157_eq entries1158_eq
      fourth1156
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1155_eq entries1156_eq entries1157_eq entries1158_eq entries1159_eq
      fourth1157
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1156_eq entries1157_eq entries1158_eq entries1159_eq entries1160_eq
      fourth1158
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1157_eq entries1158_eq entries1159_eq entries1160_eq entries1161_eq
      fourth1159

end NavierStokes.Nonuniqueness.Exact.November.Strain
