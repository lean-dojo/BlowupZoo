/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries133
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries134
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries135
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth126

/-!
# The rows 1072 to 1079 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1072` to `1079` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1072` to `fourth1079` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth134_spec` (one example): `fourthTest j` passes for the rows `1072` to `1079`.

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

/-- The tests of the fourth differences of the row `1072` pass on the stored numbers of the
rows `1070`, `1071`, `1072`, `1073`, `1074`. -/
theorem fourth1072 :
    fourthInner entries1070 entries1071 entries1072 entries1073 entries1074 = true := by
  cega

/-- The tests of the fourth differences of the row `1073` pass on the stored numbers of the
rows `1071`, `1072`, `1073`, `1074`, `1075`. -/
theorem fourth1073 :
    fourthInner entries1071 entries1072 entries1073 entries1074 entries1075 = true := by
  cega

/-- The tests of the fourth differences of the row `1074` pass on the stored numbers of the
rows `1072`, `1073`, `1074`, `1075`, `1076`. -/
theorem fourth1074 :
    fourthInner entries1072 entries1073 entries1074 entries1075 entries1076 = true := by
  cega

/-- The tests of the fourth differences of the row `1075` pass on the stored numbers of the
rows `1073`, `1074`, `1075`, `1076`, `1077`. -/
theorem fourth1075 :
    fourthInner entries1073 entries1074 entries1075 entries1076 entries1077 = true := by
  cega

/-- The tests of the fourth differences of the row `1076` pass on the stored numbers of the
rows `1074`, `1075`, `1076`, `1077`, `1078`. -/
theorem fourth1076 :
    fourthInner entries1074 entries1075 entries1076 entries1077 entries1078 = true := by
  cega

/-- The tests of the fourth differences of the row `1077` pass on the stored numbers of the
rows `1075`, `1076`, `1077`, `1078`, `1079`. -/
theorem fourth1077 :
    fourthInner entries1075 entries1076 entries1077 entries1078 entries1079 = true := by
  cega

/-- The tests of the fourth differences of the row `1078` pass on the stored numbers of the
rows `1076`, `1077`, `1078`, `1079`, `1080`. -/
theorem fourth1078 :
    fourthInner entries1076 entries1077 entries1078 entries1079 entries1080 = true := by
  cega

/-- The tests of the fourth differences of the row `1079` pass on the stored numbers of the
rows `1077`, `1078`, `1079`, `1080`, `1081`. -/
theorem fourth1079 :
    fourthInner entries1077 entries1078 entries1079 entries1080 entries1081 = true := by
  cega

/-- The test `fourthTest j` passes for `1072 ≤ j ≤ 1079`. -/
theorem fourth134_spec (j : ℕ) (ha : 1072 ≤ j) (hb : j ≤ 1079) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1070_eq entries1071_eq entries1072_eq entries1073_eq entries1074_eq
      fourth1072
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1071_eq entries1072_eq entries1073_eq entries1074_eq entries1075_eq
      fourth1073
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1072_eq entries1073_eq entries1074_eq entries1075_eq entries1076_eq
      fourth1074
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1073_eq entries1074_eq entries1075_eq entries1076_eq entries1077_eq
      fourth1075
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1074_eq entries1075_eq entries1076_eq entries1077_eq entries1078_eq
      fourth1076
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1075_eq entries1076_eq entries1077_eq entries1078_eq entries1079_eq
      fourth1077
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1076_eq entries1077_eq entries1078_eq entries1079_eq entries1080_eq
      fourth1078
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1077_eq entries1078_eq entries1079_eq entries1080_eq entries1081_eq
      fourth1079

end NavierStokes.Nonuniqueness.Exact.November.Strain
