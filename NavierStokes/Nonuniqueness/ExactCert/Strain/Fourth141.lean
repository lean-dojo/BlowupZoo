/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries140
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries141
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries142
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth133

/-!
# The rows 1128 to 1135 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1128` to `1135` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1128` to `fourth1135` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth141_spec` (one example): `fourthTest j` passes for the rows `1128` to `1135`.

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

/-- The tests of the fourth differences of the row `1128` pass on the stored numbers of the
rows `1126`, `1127`, `1128`, `1129`, `1130`. -/
theorem fourth1128 :
    fourthInner entries1126 entries1127 entries1128 entries1129 entries1130 = true := by
  cega

/-- The tests of the fourth differences of the row `1129` pass on the stored numbers of the
rows `1127`, `1128`, `1129`, `1130`, `1131`. -/
theorem fourth1129 :
    fourthInner entries1127 entries1128 entries1129 entries1130 entries1131 = true := by
  cega

/-- The tests of the fourth differences of the row `1130` pass on the stored numbers of the
rows `1128`, `1129`, `1130`, `1131`, `1132`. -/
theorem fourth1130 :
    fourthInner entries1128 entries1129 entries1130 entries1131 entries1132 = true := by
  cega

/-- The tests of the fourth differences of the row `1131` pass on the stored numbers of the
rows `1129`, `1130`, `1131`, `1132`, `1133`. -/
theorem fourth1131 :
    fourthInner entries1129 entries1130 entries1131 entries1132 entries1133 = true := by
  cega

/-- The tests of the fourth differences of the row `1132` pass on the stored numbers of the
rows `1130`, `1131`, `1132`, `1133`, `1134`. -/
theorem fourth1132 :
    fourthInner entries1130 entries1131 entries1132 entries1133 entries1134 = true := by
  cega

/-- The tests of the fourth differences of the row `1133` pass on the stored numbers of the
rows `1131`, `1132`, `1133`, `1134`, `1135`. -/
theorem fourth1133 :
    fourthInner entries1131 entries1132 entries1133 entries1134 entries1135 = true := by
  cega

/-- The tests of the fourth differences of the row `1134` pass on the stored numbers of the
rows `1132`, `1133`, `1134`, `1135`, `1136`. -/
theorem fourth1134 :
    fourthInner entries1132 entries1133 entries1134 entries1135 entries1136 = true := by
  cega

/-- The tests of the fourth differences of the row `1135` pass on the stored numbers of the
rows `1133`, `1134`, `1135`, `1136`, `1137`. -/
theorem fourth1135 :
    fourthInner entries1133 entries1134 entries1135 entries1136 entries1137 = true := by
  cega

/-- The test `fourthTest j` passes for `1128 ≤ j ≤ 1135`. -/
theorem fourth141_spec (j : ℕ) (ha : 1128 ≤ j) (hb : j ≤ 1135) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1126_eq entries1127_eq entries1128_eq entries1129_eq entries1130_eq
      fourth1128
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1127_eq entries1128_eq entries1129_eq entries1130_eq entries1131_eq
      fourth1129
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1128_eq entries1129_eq entries1130_eq entries1131_eq entries1132_eq
      fourth1130
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1129_eq entries1130_eq entries1131_eq entries1132_eq entries1133_eq
      fourth1131
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1130_eq entries1131_eq entries1132_eq entries1133_eq entries1134_eq
      fourth1132
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1131_eq entries1132_eq entries1133_eq entries1134_eq entries1135_eq
      fourth1133
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1132_eq entries1133_eq entries1134_eq entries1135_eq entries1136_eq
      fourth1134
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1133_eq entries1134_eq entries1135_eq entries1136_eq entries1137_eq
      fourth1135

end NavierStokes.Nonuniqueness.Exact.November.Strain
