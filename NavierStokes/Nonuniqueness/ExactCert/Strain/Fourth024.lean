/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries023
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries024
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries025
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth016

/-!
# The rows 192 to 199 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `192` to `199` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0192` to `fourth0199` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth024_spec` (one example): `fourthTest j` passes for the rows `192` to `199`.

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

/-- The tests of the fourth differences of the row `192` pass on the stored numbers of the
rows `190`, `191`, `192`, `193`, `194`. -/
theorem fourth0192 :
    fourthInner entries0190 entries0191 entries0192 entries0193 entries0194 = true := by
  cega

/-- The tests of the fourth differences of the row `193` pass on the stored numbers of the
rows `191`, `192`, `193`, `194`, `195`. -/
theorem fourth0193 :
    fourthInner entries0191 entries0192 entries0193 entries0194 entries0195 = true := by
  cega

/-- The tests of the fourth differences of the row `194` pass on the stored numbers of the
rows `192`, `193`, `194`, `195`, `196`. -/
theorem fourth0194 :
    fourthInner entries0192 entries0193 entries0194 entries0195 entries0196 = true := by
  cega

/-- The tests of the fourth differences of the row `195` pass on the stored numbers of the
rows `193`, `194`, `195`, `196`, `197`. -/
theorem fourth0195 :
    fourthInner entries0193 entries0194 entries0195 entries0196 entries0197 = true := by
  cega

/-- The tests of the fourth differences of the row `196` pass on the stored numbers of the
rows `194`, `195`, `196`, `197`, `198`. -/
theorem fourth0196 :
    fourthInner entries0194 entries0195 entries0196 entries0197 entries0198 = true := by
  cega

/-- The tests of the fourth differences of the row `197` pass on the stored numbers of the
rows `195`, `196`, `197`, `198`, `199`. -/
theorem fourth0197 :
    fourthInner entries0195 entries0196 entries0197 entries0198 entries0199 = true := by
  cega

/-- The tests of the fourth differences of the row `198` pass on the stored numbers of the
rows `196`, `197`, `198`, `199`, `200`. -/
theorem fourth0198 :
    fourthInner entries0196 entries0197 entries0198 entries0199 entries0200 = true := by
  cega

/-- The tests of the fourth differences of the row `199` pass on the stored numbers of the
rows `197`, `198`, `199`, `200`, `201`. -/
theorem fourth0199 :
    fourthInner entries0197 entries0198 entries0199 entries0200 entries0201 = true := by
  cega

/-- The test `fourthTest j` passes for `192 ≤ j ≤ 199`. -/
theorem fourth024_spec (j : ℕ) (ha : 192 ≤ j) (hb : j ≤ 199) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0190_eq entries0191_eq entries0192_eq entries0193_eq entries0194_eq
      fourth0192
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0191_eq entries0192_eq entries0193_eq entries0194_eq entries0195_eq
      fourth0193
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0192_eq entries0193_eq entries0194_eq entries0195_eq entries0196_eq
      fourth0194
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0193_eq entries0194_eq entries0195_eq entries0196_eq entries0197_eq
      fourth0195
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0194_eq entries0195_eq entries0196_eq entries0197_eq entries0198_eq
      fourth0196
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0195_eq entries0196_eq entries0197_eq entries0198_eq entries0199_eq
      fourth0197
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0196_eq entries0197_eq entries0198_eq entries0199_eq entries0200_eq
      fourth0198
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0197_eq entries0198_eq entries0199_eq entries0200_eq entries0201_eq
      fourth0199

end NavierStokes.Nonuniqueness.Exact.November.Strain
