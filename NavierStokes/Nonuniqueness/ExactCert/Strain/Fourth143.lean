/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries142
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries143
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries144
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth135

/-!
# The rows 1144 to 1151 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1144` to `1151` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1144` to `fourth1151` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth143_spec` (one example): `fourthTest j` passes for the rows `1144` to `1151`.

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

/-- The tests of the fourth differences of the row `1144` pass on the stored numbers of the
rows `1142`, `1143`, `1144`, `1145`, `1146`. -/
theorem fourth1144 :
    fourthInner entries1142 entries1143 entries1144 entries1145 entries1146 = true := by
  cega

/-- The tests of the fourth differences of the row `1145` pass on the stored numbers of the
rows `1143`, `1144`, `1145`, `1146`, `1147`. -/
theorem fourth1145 :
    fourthInner entries1143 entries1144 entries1145 entries1146 entries1147 = true := by
  cega

/-- The tests of the fourth differences of the row `1146` pass on the stored numbers of the
rows `1144`, `1145`, `1146`, `1147`, `1148`. -/
theorem fourth1146 :
    fourthInner entries1144 entries1145 entries1146 entries1147 entries1148 = true := by
  cega

/-- The tests of the fourth differences of the row `1147` pass on the stored numbers of the
rows `1145`, `1146`, `1147`, `1148`, `1149`. -/
theorem fourth1147 :
    fourthInner entries1145 entries1146 entries1147 entries1148 entries1149 = true := by
  cega

/-- The tests of the fourth differences of the row `1148` pass on the stored numbers of the
rows `1146`, `1147`, `1148`, `1149`, `1150`. -/
theorem fourth1148 :
    fourthInner entries1146 entries1147 entries1148 entries1149 entries1150 = true := by
  cega

/-- The tests of the fourth differences of the row `1149` pass on the stored numbers of the
rows `1147`, `1148`, `1149`, `1150`, `1151`. -/
theorem fourth1149 :
    fourthInner entries1147 entries1148 entries1149 entries1150 entries1151 = true := by
  cega

/-- The tests of the fourth differences of the row `1150` pass on the stored numbers of the
rows `1148`, `1149`, `1150`, `1151`, `1152`. -/
theorem fourth1150 :
    fourthInner entries1148 entries1149 entries1150 entries1151 entries1152 = true := by
  cega

/-- The tests of the fourth differences of the row `1151` pass on the stored numbers of the
rows `1149`, `1150`, `1151`, `1152`, `1153`. -/
theorem fourth1151 :
    fourthInner entries1149 entries1150 entries1151 entries1152 entries1153 = true := by
  cega

/-- The test `fourthTest j` passes for `1144 ≤ j ≤ 1151`. -/
theorem fourth143_spec (j : ℕ) (ha : 1144 ≤ j) (hb : j ≤ 1151) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1142_eq entries1143_eq entries1144_eq entries1145_eq entries1146_eq
      fourth1144
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1143_eq entries1144_eq entries1145_eq entries1146_eq entries1147_eq
      fourth1145
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1144_eq entries1145_eq entries1146_eq entries1147_eq entries1148_eq
      fourth1146
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1145_eq entries1146_eq entries1147_eq entries1148_eq entries1149_eq
      fourth1147
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1146_eq entries1147_eq entries1148_eq entries1149_eq entries1150_eq
      fourth1148
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1147_eq entries1148_eq entries1149_eq entries1150_eq entries1151_eq
      fourth1149
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1148_eq entries1149_eq entries1150_eq entries1151_eq entries1152_eq
      fourth1150
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1149_eq entries1150_eq entries1151_eq entries1152_eq entries1153_eq
      fourth1151

end NavierStokes.Nonuniqueness.Exact.November.Strain
