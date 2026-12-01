/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries018
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries019
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries020
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth011

/-!
# The rows 152 to 159 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `152` to `159` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0152` to `fourth0159` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth019_spec` (one example): `fourthTest j` passes for the rows `152` to `159`.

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

/-- The tests of the fourth differences of the row `152` pass on the stored numbers of the
rows `150`, `151`, `152`, `153`, `154`. -/
theorem fourth0152 :
    fourthInner entries0150 entries0151 entries0152 entries0153 entries0154 = true := by
  cega

/-- The tests of the fourth differences of the row `153` pass on the stored numbers of the
rows `151`, `152`, `153`, `154`, `155`. -/
theorem fourth0153 :
    fourthInner entries0151 entries0152 entries0153 entries0154 entries0155 = true := by
  cega

/-- The tests of the fourth differences of the row `154` pass on the stored numbers of the
rows `152`, `153`, `154`, `155`, `156`. -/
theorem fourth0154 :
    fourthInner entries0152 entries0153 entries0154 entries0155 entries0156 = true := by
  cega

/-- The tests of the fourth differences of the row `155` pass on the stored numbers of the
rows `153`, `154`, `155`, `156`, `157`. -/
theorem fourth0155 :
    fourthInner entries0153 entries0154 entries0155 entries0156 entries0157 = true := by
  cega

/-- The tests of the fourth differences of the row `156` pass on the stored numbers of the
rows `154`, `155`, `156`, `157`, `158`. -/
theorem fourth0156 :
    fourthInner entries0154 entries0155 entries0156 entries0157 entries0158 = true := by
  cega

/-- The tests of the fourth differences of the row `157` pass on the stored numbers of the
rows `155`, `156`, `157`, `158`, `159`. -/
theorem fourth0157 :
    fourthInner entries0155 entries0156 entries0157 entries0158 entries0159 = true := by
  cega

/-- The tests of the fourth differences of the row `158` pass on the stored numbers of the
rows `156`, `157`, `158`, `159`, `160`. -/
theorem fourth0158 :
    fourthInner entries0156 entries0157 entries0158 entries0159 entries0160 = true := by
  cega

/-- The tests of the fourth differences of the row `159` pass on the stored numbers of the
rows `157`, `158`, `159`, `160`, `161`. -/
theorem fourth0159 :
    fourthInner entries0157 entries0158 entries0159 entries0160 entries0161 = true := by
  cega

/-- The test `fourthTest j` passes for `152 ≤ j ≤ 159`. -/
theorem fourth019_spec (j : ℕ) (ha : 152 ≤ j) (hb : j ≤ 159) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0150_eq entries0151_eq entries0152_eq entries0153_eq entries0154_eq
      fourth0152
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0151_eq entries0152_eq entries0153_eq entries0154_eq entries0155_eq
      fourth0153
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0152_eq entries0153_eq entries0154_eq entries0155_eq entries0156_eq
      fourth0154
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0153_eq entries0154_eq entries0155_eq entries0156_eq entries0157_eq
      fourth0155
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0154_eq entries0155_eq entries0156_eq entries0157_eq entries0158_eq
      fourth0156
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0155_eq entries0156_eq entries0157_eq entries0158_eq entries0159_eq
      fourth0157
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0156_eq entries0157_eq entries0158_eq entries0159_eq entries0160_eq
      fourth0158
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0157_eq entries0158_eq entries0159_eq entries0160_eq entries0161_eq
      fourth0159

end NavierStokes.Nonuniqueness.Exact.November.Strain
