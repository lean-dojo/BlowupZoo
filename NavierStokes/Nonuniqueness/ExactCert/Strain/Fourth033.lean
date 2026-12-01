/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries032
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries033
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries034
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth025

/-!
# The rows 264 to 271 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `264` to `271` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0264` to `fourth0271` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth033_spec` (one example): `fourthTest j` passes for the rows `264` to `271`.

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

/-- The tests of the fourth differences of the row `264` pass on the stored numbers of the
rows `262`, `263`, `264`, `265`, `266`. -/
theorem fourth0264 :
    fourthInner entries0262 entries0263 entries0264 entries0265 entries0266 = true := by
  cega

/-- The tests of the fourth differences of the row `265` pass on the stored numbers of the
rows `263`, `264`, `265`, `266`, `267`. -/
theorem fourth0265 :
    fourthInner entries0263 entries0264 entries0265 entries0266 entries0267 = true := by
  cega

/-- The tests of the fourth differences of the row `266` pass on the stored numbers of the
rows `264`, `265`, `266`, `267`, `268`. -/
theorem fourth0266 :
    fourthInner entries0264 entries0265 entries0266 entries0267 entries0268 = true := by
  cega

/-- The tests of the fourth differences of the row `267` pass on the stored numbers of the
rows `265`, `266`, `267`, `268`, `269`. -/
theorem fourth0267 :
    fourthInner entries0265 entries0266 entries0267 entries0268 entries0269 = true := by
  cega

/-- The tests of the fourth differences of the row `268` pass on the stored numbers of the
rows `266`, `267`, `268`, `269`, `270`. -/
theorem fourth0268 :
    fourthInner entries0266 entries0267 entries0268 entries0269 entries0270 = true := by
  cega

/-- The tests of the fourth differences of the row `269` pass on the stored numbers of the
rows `267`, `268`, `269`, `270`, `271`. -/
theorem fourth0269 :
    fourthInner entries0267 entries0268 entries0269 entries0270 entries0271 = true := by
  cega

/-- The tests of the fourth differences of the row `270` pass on the stored numbers of the
rows `268`, `269`, `270`, `271`, `272`. -/
theorem fourth0270 :
    fourthInner entries0268 entries0269 entries0270 entries0271 entries0272 = true := by
  cega

/-- The tests of the fourth differences of the row `271` pass on the stored numbers of the
rows `269`, `270`, `271`, `272`, `273`. -/
theorem fourth0271 :
    fourthInner entries0269 entries0270 entries0271 entries0272 entries0273 = true := by
  cega

/-- The test `fourthTest j` passes for `264 ≤ j ≤ 271`. -/
theorem fourth033_spec (j : ℕ) (ha : 264 ≤ j) (hb : j ≤ 271) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0262_eq entries0263_eq entries0264_eq entries0265_eq entries0266_eq
      fourth0264
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0263_eq entries0264_eq entries0265_eq entries0266_eq entries0267_eq
      fourth0265
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0264_eq entries0265_eq entries0266_eq entries0267_eq entries0268_eq
      fourth0266
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0265_eq entries0266_eq entries0267_eq entries0268_eq entries0269_eq
      fourth0267
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0266_eq entries0267_eq entries0268_eq entries0269_eq entries0270_eq
      fourth0268
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0267_eq entries0268_eq entries0269_eq entries0270_eq entries0271_eq
      fourth0269
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0268_eq entries0269_eq entries0270_eq entries0271_eq entries0272_eq
      fourth0270
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0269_eq entries0270_eq entries0271_eq entries0272_eq entries0273_eq
      fourth0271

end NavierStokes.Nonuniqueness.Exact.November.Strain
