/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries145
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries146
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries147
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth138

/-!
# The rows 1168 to 1175 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1168` to `1175` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1168` to `fourth1175` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth146_spec` (one example): `fourthTest j` passes for the rows `1168` to `1175`.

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

/-- The tests of the fourth differences of the row `1168` pass on the stored numbers of the
rows `1166`, `1167`, `1168`, `1169`, `1170`. -/
theorem fourth1168 :
    fourthInner entries1166 entries1167 entries1168 entries1169 entries1170 = true := by
  cega

/-- The tests of the fourth differences of the row `1169` pass on the stored numbers of the
rows `1167`, `1168`, `1169`, `1170`, `1171`. -/
theorem fourth1169 :
    fourthInner entries1167 entries1168 entries1169 entries1170 entries1171 = true := by
  cega

/-- The tests of the fourth differences of the row `1170` pass on the stored numbers of the
rows `1168`, `1169`, `1170`, `1171`, `1172`. -/
theorem fourth1170 :
    fourthInner entries1168 entries1169 entries1170 entries1171 entries1172 = true := by
  cega

/-- The tests of the fourth differences of the row `1171` pass on the stored numbers of the
rows `1169`, `1170`, `1171`, `1172`, `1173`. -/
theorem fourth1171 :
    fourthInner entries1169 entries1170 entries1171 entries1172 entries1173 = true := by
  cega

/-- The tests of the fourth differences of the row `1172` pass on the stored numbers of the
rows `1170`, `1171`, `1172`, `1173`, `1174`. -/
theorem fourth1172 :
    fourthInner entries1170 entries1171 entries1172 entries1173 entries1174 = true := by
  cega

/-- The tests of the fourth differences of the row `1173` pass on the stored numbers of the
rows `1171`, `1172`, `1173`, `1174`, `1175`. -/
theorem fourth1173 :
    fourthInner entries1171 entries1172 entries1173 entries1174 entries1175 = true := by
  cega

/-- The tests of the fourth differences of the row `1174` pass on the stored numbers of the
rows `1172`, `1173`, `1174`, `1175`, `1176`. -/
theorem fourth1174 :
    fourthInner entries1172 entries1173 entries1174 entries1175 entries1176 = true := by
  cega

/-- The tests of the fourth differences of the row `1175` pass on the stored numbers of the
rows `1173`, `1174`, `1175`, `1176`, `1177`. -/
theorem fourth1175 :
    fourthInner entries1173 entries1174 entries1175 entries1176 entries1177 = true := by
  cega

/-- The test `fourthTest j` passes for `1168 ≤ j ≤ 1175`. -/
theorem fourth146_spec (j : ℕ) (ha : 1168 ≤ j) (hb : j ≤ 1175) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1166_eq entries1167_eq entries1168_eq entries1169_eq entries1170_eq
      fourth1168
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1167_eq entries1168_eq entries1169_eq entries1170_eq entries1171_eq
      fourth1169
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1168_eq entries1169_eq entries1170_eq entries1171_eq entries1172_eq
      fourth1170
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1169_eq entries1170_eq entries1171_eq entries1172_eq entries1173_eq
      fourth1171
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1170_eq entries1171_eq entries1172_eq entries1173_eq entries1174_eq
      fourth1172
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1171_eq entries1172_eq entries1173_eq entries1174_eq entries1175_eq
      fourth1173
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1172_eq entries1173_eq entries1174_eq entries1175_eq entries1176_eq
      fourth1174
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1173_eq entries1174_eq entries1175_eq entries1176_eq entries1177_eq
      fourth1175

end NavierStokes.Nonuniqueness.Exact.November.Strain
