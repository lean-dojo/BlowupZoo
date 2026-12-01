/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries146
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries147
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries148
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth139

/-!
# The rows 1176 to 1183 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1176` to `1183` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1176` to `fourth1183` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth147_spec` (one example): `fourthTest j` passes for the rows `1176` to `1183`.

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

/-- The tests of the fourth differences of the row `1176` pass on the stored numbers of the
rows `1174`, `1175`, `1176`, `1177`, `1178`. -/
theorem fourth1176 :
    fourthInner entries1174 entries1175 entries1176 entries1177 entries1178 = true := by
  cega

/-- The tests of the fourth differences of the row `1177` pass on the stored numbers of the
rows `1175`, `1176`, `1177`, `1178`, `1179`. -/
theorem fourth1177 :
    fourthInner entries1175 entries1176 entries1177 entries1178 entries1179 = true := by
  cega

/-- The tests of the fourth differences of the row `1178` pass on the stored numbers of the
rows `1176`, `1177`, `1178`, `1179`, `1180`. -/
theorem fourth1178 :
    fourthInner entries1176 entries1177 entries1178 entries1179 entries1180 = true := by
  cega

/-- The tests of the fourth differences of the row `1179` pass on the stored numbers of the
rows `1177`, `1178`, `1179`, `1180`, `1181`. -/
theorem fourth1179 :
    fourthInner entries1177 entries1178 entries1179 entries1180 entries1181 = true := by
  cega

/-- The tests of the fourth differences of the row `1180` pass on the stored numbers of the
rows `1178`, `1179`, `1180`, `1181`, `1182`. -/
theorem fourth1180 :
    fourthInner entries1178 entries1179 entries1180 entries1181 entries1182 = true := by
  cega

/-- The tests of the fourth differences of the row `1181` pass on the stored numbers of the
rows `1179`, `1180`, `1181`, `1182`, `1183`. -/
theorem fourth1181 :
    fourthInner entries1179 entries1180 entries1181 entries1182 entries1183 = true := by
  cega

/-- The tests of the fourth differences of the row `1182` pass on the stored numbers of the
rows `1180`, `1181`, `1182`, `1183`, `1184`. -/
theorem fourth1182 :
    fourthInner entries1180 entries1181 entries1182 entries1183 entries1184 = true := by
  cega

/-- The tests of the fourth differences of the row `1183` pass on the stored numbers of the
rows `1181`, `1182`, `1183`, `1184`, `1185`. -/
theorem fourth1183 :
    fourthInner entries1181 entries1182 entries1183 entries1184 entries1185 = true := by
  cega

/-- The test `fourthTest j` passes for `1176 ≤ j ≤ 1183`. -/
theorem fourth147_spec (j : ℕ) (ha : 1176 ≤ j) (hb : j ≤ 1183) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1174_eq entries1175_eq entries1176_eq entries1177_eq entries1178_eq
      fourth1176
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1175_eq entries1176_eq entries1177_eq entries1178_eq entries1179_eq
      fourth1177
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1176_eq entries1177_eq entries1178_eq entries1179_eq entries1180_eq
      fourth1178
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1177_eq entries1178_eq entries1179_eq entries1180_eq entries1181_eq
      fourth1179
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1178_eq entries1179_eq entries1180_eq entries1181_eq entries1182_eq
      fourth1180
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1179_eq entries1180_eq entries1181_eq entries1182_eq entries1183_eq
      fourth1181
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1180_eq entries1181_eq entries1182_eq entries1183_eq entries1184_eq
      fourth1182
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1181_eq entries1182_eq entries1183_eq entries1184_eq entries1185_eq
      fourth1183

end NavierStokes.Nonuniqueness.Exact.November.Strain
