/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries020
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries021
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries022
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth013

/-!
# The rows 168 to 175 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `168` to `175` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0168` to `fourth0175` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth021_spec` (one example): `fourthTest j` passes for the rows `168` to `175`.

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

/-- The tests of the fourth differences of the row `168` pass on the stored numbers of the
rows `166`, `167`, `168`, `169`, `170`. -/
theorem fourth0168 :
    fourthInner entries0166 entries0167 entries0168 entries0169 entries0170 = true := by
  cega

/-- The tests of the fourth differences of the row `169` pass on the stored numbers of the
rows `167`, `168`, `169`, `170`, `171`. -/
theorem fourth0169 :
    fourthInner entries0167 entries0168 entries0169 entries0170 entries0171 = true := by
  cega

/-- The tests of the fourth differences of the row `170` pass on the stored numbers of the
rows `168`, `169`, `170`, `171`, `172`. -/
theorem fourth0170 :
    fourthInner entries0168 entries0169 entries0170 entries0171 entries0172 = true := by
  cega

/-- The tests of the fourth differences of the row `171` pass on the stored numbers of the
rows `169`, `170`, `171`, `172`, `173`. -/
theorem fourth0171 :
    fourthInner entries0169 entries0170 entries0171 entries0172 entries0173 = true := by
  cega

/-- The tests of the fourth differences of the row `172` pass on the stored numbers of the
rows `170`, `171`, `172`, `173`, `174`. -/
theorem fourth0172 :
    fourthInner entries0170 entries0171 entries0172 entries0173 entries0174 = true := by
  cega

/-- The tests of the fourth differences of the row `173` pass on the stored numbers of the
rows `171`, `172`, `173`, `174`, `175`. -/
theorem fourth0173 :
    fourthInner entries0171 entries0172 entries0173 entries0174 entries0175 = true := by
  cega

/-- The tests of the fourth differences of the row `174` pass on the stored numbers of the
rows `172`, `173`, `174`, `175`, `176`. -/
theorem fourth0174 :
    fourthInner entries0172 entries0173 entries0174 entries0175 entries0176 = true := by
  cega

/-- The tests of the fourth differences of the row `175` pass on the stored numbers of the
rows `173`, `174`, `175`, `176`, `177`. -/
theorem fourth0175 :
    fourthInner entries0173 entries0174 entries0175 entries0176 entries0177 = true := by
  cega

/-- The test `fourthTest j` passes for `168 ≤ j ≤ 175`. -/
theorem fourth021_spec (j : ℕ) (ha : 168 ≤ j) (hb : j ≤ 175) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0166_eq entries0167_eq entries0168_eq entries0169_eq entries0170_eq
      fourth0168
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0167_eq entries0168_eq entries0169_eq entries0170_eq entries0171_eq
      fourth0169
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0168_eq entries0169_eq entries0170_eq entries0171_eq entries0172_eq
      fourth0170
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0169_eq entries0170_eq entries0171_eq entries0172_eq entries0173_eq
      fourth0171
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0170_eq entries0171_eq entries0172_eq entries0173_eq entries0174_eq
      fourth0172
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0171_eq entries0172_eq entries0173_eq entries0174_eq entries0175_eq
      fourth0173
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0172_eq entries0173_eq entries0174_eq entries0175_eq entries0176_eq
      fourth0174
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0173_eq entries0174_eq entries0175_eq entries0176_eq entries0177_eq
      fourth0175

end NavierStokes.Nonuniqueness.Exact.November.Strain
