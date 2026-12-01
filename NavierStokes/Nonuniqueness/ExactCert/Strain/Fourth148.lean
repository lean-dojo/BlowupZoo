/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries147
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries148
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries149
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth140

/-!
# The rows 1184 to 1191 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1184` to `1191` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1184` to `fourth1191` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth148_spec` (one example): `fourthTest j` passes for the rows `1184` to `1191`.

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

/-- The tests of the fourth differences of the row `1184` pass on the stored numbers of the
rows `1182`, `1183`, `1184`, `1185`, `1186`. -/
theorem fourth1184 :
    fourthInner entries1182 entries1183 entries1184 entries1185 entries1186 = true := by
  cega

/-- The tests of the fourth differences of the row `1185` pass on the stored numbers of the
rows `1183`, `1184`, `1185`, `1186`, `1187`. -/
theorem fourth1185 :
    fourthInner entries1183 entries1184 entries1185 entries1186 entries1187 = true := by
  cega

/-- The tests of the fourth differences of the row `1186` pass on the stored numbers of the
rows `1184`, `1185`, `1186`, `1187`, `1188`. -/
theorem fourth1186 :
    fourthInner entries1184 entries1185 entries1186 entries1187 entries1188 = true := by
  cega

/-- The tests of the fourth differences of the row `1187` pass on the stored numbers of the
rows `1185`, `1186`, `1187`, `1188`, `1189`. -/
theorem fourth1187 :
    fourthInner entries1185 entries1186 entries1187 entries1188 entries1189 = true := by
  cega

/-- The tests of the fourth differences of the row `1188` pass on the stored numbers of the
rows `1186`, `1187`, `1188`, `1189`, `1190`. -/
theorem fourth1188 :
    fourthInner entries1186 entries1187 entries1188 entries1189 entries1190 = true := by
  cega

/-- The tests of the fourth differences of the row `1189` pass on the stored numbers of the
rows `1187`, `1188`, `1189`, `1190`, `1191`. -/
theorem fourth1189 :
    fourthInner entries1187 entries1188 entries1189 entries1190 entries1191 = true := by
  cega

/-- The tests of the fourth differences of the row `1190` pass on the stored numbers of the
rows `1188`, `1189`, `1190`, `1191`, `1192`. -/
theorem fourth1190 :
    fourthInner entries1188 entries1189 entries1190 entries1191 entries1192 = true := by
  cega

/-- The tests of the fourth differences of the row `1191` pass on the stored numbers of the
rows `1189`, `1190`, `1191`, `1192`, `1193`. -/
theorem fourth1191 :
    fourthInner entries1189 entries1190 entries1191 entries1192 entries1193 = true := by
  cega

/-- The test `fourthTest j` passes for `1184 ≤ j ≤ 1191`. -/
theorem fourth148_spec (j : ℕ) (ha : 1184 ≤ j) (hb : j ≤ 1191) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1182_eq entries1183_eq entries1184_eq entries1185_eq entries1186_eq
      fourth1184
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1183_eq entries1184_eq entries1185_eq entries1186_eq entries1187_eq
      fourth1185
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1184_eq entries1185_eq entries1186_eq entries1187_eq entries1188_eq
      fourth1186
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1185_eq entries1186_eq entries1187_eq entries1188_eq entries1189_eq
      fourth1187
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1186_eq entries1187_eq entries1188_eq entries1189_eq entries1190_eq
      fourth1188
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1187_eq entries1188_eq entries1189_eq entries1190_eq entries1191_eq
      fourth1189
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1188_eq entries1189_eq entries1190_eq entries1191_eq entries1192_eq
      fourth1190
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1189_eq entries1190_eq entries1191_eq entries1192_eq entries1193_eq
      fourth1191

end NavierStokes.Nonuniqueness.Exact.November.Strain
