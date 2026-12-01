/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries144
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries145
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries146
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth137

/-!
# The rows 1160 to 1167 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1160` to `1167` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1160` to `fourth1167` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth145_spec` (one example): `fourthTest j` passes for the rows `1160` to `1167`.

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

/-- The tests of the fourth differences of the row `1160` pass on the stored numbers of the
rows `1158`, `1159`, `1160`, `1161`, `1162`. -/
theorem fourth1160 :
    fourthInner entries1158 entries1159 entries1160 entries1161 entries1162 = true := by
  cega

/-- The tests of the fourth differences of the row `1161` pass on the stored numbers of the
rows `1159`, `1160`, `1161`, `1162`, `1163`. -/
theorem fourth1161 :
    fourthInner entries1159 entries1160 entries1161 entries1162 entries1163 = true := by
  cega

/-- The tests of the fourth differences of the row `1162` pass on the stored numbers of the
rows `1160`, `1161`, `1162`, `1163`, `1164`. -/
theorem fourth1162 :
    fourthInner entries1160 entries1161 entries1162 entries1163 entries1164 = true := by
  cega

/-- The tests of the fourth differences of the row `1163` pass on the stored numbers of the
rows `1161`, `1162`, `1163`, `1164`, `1165`. -/
theorem fourth1163 :
    fourthInner entries1161 entries1162 entries1163 entries1164 entries1165 = true := by
  cega

/-- The tests of the fourth differences of the row `1164` pass on the stored numbers of the
rows `1162`, `1163`, `1164`, `1165`, `1166`. -/
theorem fourth1164 :
    fourthInner entries1162 entries1163 entries1164 entries1165 entries1166 = true := by
  cega

/-- The tests of the fourth differences of the row `1165` pass on the stored numbers of the
rows `1163`, `1164`, `1165`, `1166`, `1167`. -/
theorem fourth1165 :
    fourthInner entries1163 entries1164 entries1165 entries1166 entries1167 = true := by
  cega

/-- The tests of the fourth differences of the row `1166` pass on the stored numbers of the
rows `1164`, `1165`, `1166`, `1167`, `1168`. -/
theorem fourth1166 :
    fourthInner entries1164 entries1165 entries1166 entries1167 entries1168 = true := by
  cega

/-- The tests of the fourth differences of the row `1167` pass on the stored numbers of the
rows `1165`, `1166`, `1167`, `1168`, `1169`. -/
theorem fourth1167 :
    fourthInner entries1165 entries1166 entries1167 entries1168 entries1169 = true := by
  cega

/-- The test `fourthTest j` passes for `1160 ≤ j ≤ 1167`. -/
theorem fourth145_spec (j : ℕ) (ha : 1160 ≤ j) (hb : j ≤ 1167) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1158_eq entries1159_eq entries1160_eq entries1161_eq entries1162_eq
      fourth1160
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1159_eq entries1160_eq entries1161_eq entries1162_eq entries1163_eq
      fourth1161
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1160_eq entries1161_eq entries1162_eq entries1163_eq entries1164_eq
      fourth1162
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1161_eq entries1162_eq entries1163_eq entries1164_eq entries1165_eq
      fourth1163
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1162_eq entries1163_eq entries1164_eq entries1165_eq entries1166_eq
      fourth1164
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1163_eq entries1164_eq entries1165_eq entries1166_eq entries1167_eq
      fourth1165
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1164_eq entries1165_eq entries1166_eq entries1167_eq entries1168_eq
      fourth1166
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1165_eq entries1166_eq entries1167_eq entries1168_eq entries1169_eq
      fourth1167

end NavierStokes.Nonuniqueness.Exact.November.Strain
