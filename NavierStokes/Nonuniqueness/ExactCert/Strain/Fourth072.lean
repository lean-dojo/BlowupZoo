/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries071
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries072
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries073
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth064

/-!
# The rows 576 to 583 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `576` to `583` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0576` to `fourth0583` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth072_spec` (one example): `fourthTest j` passes for the rows `576` to `583`.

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

/-- The tests of the fourth differences of the row `576` pass on the stored numbers of the
rows `574`, `575`, `576`, `577`, `578`. -/
theorem fourth0576 :
    fourthInner entries0574 entries0575 entries0576 entries0577 entries0578 = true := by
  cega

/-- The tests of the fourth differences of the row `577` pass on the stored numbers of the
rows `575`, `576`, `577`, `578`, `579`. -/
theorem fourth0577 :
    fourthInner entries0575 entries0576 entries0577 entries0578 entries0579 = true := by
  cega

/-- The tests of the fourth differences of the row `578` pass on the stored numbers of the
rows `576`, `577`, `578`, `579`, `580`. -/
theorem fourth0578 :
    fourthInner entries0576 entries0577 entries0578 entries0579 entries0580 = true := by
  cega

/-- The tests of the fourth differences of the row `579` pass on the stored numbers of the
rows `577`, `578`, `579`, `580`, `581`. -/
theorem fourth0579 :
    fourthInner entries0577 entries0578 entries0579 entries0580 entries0581 = true := by
  cega

/-- The tests of the fourth differences of the row `580` pass on the stored numbers of the
rows `578`, `579`, `580`, `581`, `582`. -/
theorem fourth0580 :
    fourthInner entries0578 entries0579 entries0580 entries0581 entries0582 = true := by
  cega

/-- The tests of the fourth differences of the row `581` pass on the stored numbers of the
rows `579`, `580`, `581`, `582`, `583`. -/
theorem fourth0581 :
    fourthInner entries0579 entries0580 entries0581 entries0582 entries0583 = true := by
  cega

/-- The tests of the fourth differences of the row `582` pass on the stored numbers of the
rows `580`, `581`, `582`, `583`, `584`. -/
theorem fourth0582 :
    fourthInner entries0580 entries0581 entries0582 entries0583 entries0584 = true := by
  cega

/-- The tests of the fourth differences of the row `583` pass on the stored numbers of the
rows `581`, `582`, `583`, `584`, `585`. -/
theorem fourth0583 :
    fourthInner entries0581 entries0582 entries0583 entries0584 entries0585 = true := by
  cega

/-- The test `fourthTest j` passes for `576 ≤ j ≤ 583`. -/
theorem fourth072_spec (j : ℕ) (ha : 576 ≤ j) (hb : j ≤ 583) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0574_eq entries0575_eq entries0576_eq entries0577_eq entries0578_eq
      fourth0576
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0575_eq entries0576_eq entries0577_eq entries0578_eq entries0579_eq
      fourth0577
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0576_eq entries0577_eq entries0578_eq entries0579_eq entries0580_eq
      fourth0578
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0577_eq entries0578_eq entries0579_eq entries0580_eq entries0581_eq
      fourth0579
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0578_eq entries0579_eq entries0580_eq entries0581_eq entries0582_eq
      fourth0580
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0579_eq entries0580_eq entries0581_eq entries0582_eq entries0583_eq
      fourth0581
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0580_eq entries0581_eq entries0582_eq entries0583_eq entries0584_eq
      fourth0582
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0581_eq entries0582_eq entries0583_eq entries0584_eq entries0585_eq
      fourth0583

end NavierStokes.Nonuniqueness.Exact.November.Strain
