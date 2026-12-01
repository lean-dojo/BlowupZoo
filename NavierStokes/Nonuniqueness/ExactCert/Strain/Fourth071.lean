/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries070
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries071
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries072
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth063

/-!
# The rows 568 to 575 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `568` to `575` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0568` to `fourth0575` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth071_spec` (one example): `fourthTest j` passes for the rows `568` to `575`.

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

/-- The tests of the fourth differences of the row `568` pass on the stored numbers of the
rows `566`, `567`, `568`, `569`, `570`. -/
theorem fourth0568 :
    fourthInner entries0566 entries0567 entries0568 entries0569 entries0570 = true := by
  cega

/-- The tests of the fourth differences of the row `569` pass on the stored numbers of the
rows `567`, `568`, `569`, `570`, `571`. -/
theorem fourth0569 :
    fourthInner entries0567 entries0568 entries0569 entries0570 entries0571 = true := by
  cega

/-- The tests of the fourth differences of the row `570` pass on the stored numbers of the
rows `568`, `569`, `570`, `571`, `572`. -/
theorem fourth0570 :
    fourthInner entries0568 entries0569 entries0570 entries0571 entries0572 = true := by
  cega

/-- The tests of the fourth differences of the row `571` pass on the stored numbers of the
rows `569`, `570`, `571`, `572`, `573`. -/
theorem fourth0571 :
    fourthInner entries0569 entries0570 entries0571 entries0572 entries0573 = true := by
  cega

/-- The tests of the fourth differences of the row `572` pass on the stored numbers of the
rows `570`, `571`, `572`, `573`, `574`. -/
theorem fourth0572 :
    fourthInner entries0570 entries0571 entries0572 entries0573 entries0574 = true := by
  cega

/-- The tests of the fourth differences of the row `573` pass on the stored numbers of the
rows `571`, `572`, `573`, `574`, `575`. -/
theorem fourth0573 :
    fourthInner entries0571 entries0572 entries0573 entries0574 entries0575 = true := by
  cega

/-- The tests of the fourth differences of the row `574` pass on the stored numbers of the
rows `572`, `573`, `574`, `575`, `576`. -/
theorem fourth0574 :
    fourthInner entries0572 entries0573 entries0574 entries0575 entries0576 = true := by
  cega

/-- The tests of the fourth differences of the row `575` pass on the stored numbers of the
rows `573`, `574`, `575`, `576`, `577`. -/
theorem fourth0575 :
    fourthInner entries0573 entries0574 entries0575 entries0576 entries0577 = true := by
  cega

/-- The test `fourthTest j` passes for `568 ≤ j ≤ 575`. -/
theorem fourth071_spec (j : ℕ) (ha : 568 ≤ j) (hb : j ≤ 575) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0566_eq entries0567_eq entries0568_eq entries0569_eq entries0570_eq
      fourth0568
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0567_eq entries0568_eq entries0569_eq entries0570_eq entries0571_eq
      fourth0569
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0568_eq entries0569_eq entries0570_eq entries0571_eq entries0572_eq
      fourth0570
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0569_eq entries0570_eq entries0571_eq entries0572_eq entries0573_eq
      fourth0571
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0570_eq entries0571_eq entries0572_eq entries0573_eq entries0574_eq
      fourth0572
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0571_eq entries0572_eq entries0573_eq entries0574_eq entries0575_eq
      fourth0573
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0572_eq entries0573_eq entries0574_eq entries0575_eq entries0576_eq
      fourth0574
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0573_eq entries0574_eq entries0575_eq entries0576_eq entries0577_eq
      fourth0575

end NavierStokes.Nonuniqueness.Exact.November.Strain
