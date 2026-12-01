/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries135
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries136
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries137
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth128

/-!
# The rows 1088 to 1095 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1088` to `1095` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1088` to `fourth1095` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth136_spec` (one example): `fourthTest j` passes for the rows `1088` to `1095`.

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

/-- The tests of the fourth differences of the row `1088` pass on the stored numbers of the
rows `1086`, `1087`, `1088`, `1089`, `1090`. -/
theorem fourth1088 :
    fourthInner entries1086 entries1087 entries1088 entries1089 entries1090 = true := by
  cega

/-- The tests of the fourth differences of the row `1089` pass on the stored numbers of the
rows `1087`, `1088`, `1089`, `1090`, `1091`. -/
theorem fourth1089 :
    fourthInner entries1087 entries1088 entries1089 entries1090 entries1091 = true := by
  cega

/-- The tests of the fourth differences of the row `1090` pass on the stored numbers of the
rows `1088`, `1089`, `1090`, `1091`, `1092`. -/
theorem fourth1090 :
    fourthInner entries1088 entries1089 entries1090 entries1091 entries1092 = true := by
  cega

/-- The tests of the fourth differences of the row `1091` pass on the stored numbers of the
rows `1089`, `1090`, `1091`, `1092`, `1093`. -/
theorem fourth1091 :
    fourthInner entries1089 entries1090 entries1091 entries1092 entries1093 = true := by
  cega

/-- The tests of the fourth differences of the row `1092` pass on the stored numbers of the
rows `1090`, `1091`, `1092`, `1093`, `1094`. -/
theorem fourth1092 :
    fourthInner entries1090 entries1091 entries1092 entries1093 entries1094 = true := by
  cega

/-- The tests of the fourth differences of the row `1093` pass on the stored numbers of the
rows `1091`, `1092`, `1093`, `1094`, `1095`. -/
theorem fourth1093 :
    fourthInner entries1091 entries1092 entries1093 entries1094 entries1095 = true := by
  cega

/-- The tests of the fourth differences of the row `1094` pass on the stored numbers of the
rows `1092`, `1093`, `1094`, `1095`, `1096`. -/
theorem fourth1094 :
    fourthInner entries1092 entries1093 entries1094 entries1095 entries1096 = true := by
  cega

/-- The tests of the fourth differences of the row `1095` pass on the stored numbers of the
rows `1093`, `1094`, `1095`, `1096`, `1097`. -/
theorem fourth1095 :
    fourthInner entries1093 entries1094 entries1095 entries1096 entries1097 = true := by
  cega

/-- The test `fourthTest j` passes for `1088 ≤ j ≤ 1095`. -/
theorem fourth136_spec (j : ℕ) (ha : 1088 ≤ j) (hb : j ≤ 1095) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1086_eq entries1087_eq entries1088_eq entries1089_eq entries1090_eq
      fourth1088
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1087_eq entries1088_eq entries1089_eq entries1090_eq entries1091_eq
      fourth1089
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1088_eq entries1089_eq entries1090_eq entries1091_eq entries1092_eq
      fourth1090
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1089_eq entries1090_eq entries1091_eq entries1092_eq entries1093_eq
      fourth1091
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1090_eq entries1091_eq entries1092_eq entries1093_eq entries1094_eq
      fourth1092
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1091_eq entries1092_eq entries1093_eq entries1094_eq entries1095_eq
      fourth1093
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1092_eq entries1093_eq entries1094_eq entries1095_eq entries1096_eq
      fourth1094
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1093_eq entries1094_eq entries1095_eq entries1096_eq entries1097_eq
      fourth1095

end NavierStokes.Nonuniqueness.Exact.November.Strain
