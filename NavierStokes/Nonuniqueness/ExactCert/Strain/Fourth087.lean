/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries086
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries087
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries088
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth079

/-!
# The rows 696 to 703 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `696` to `703` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0696` to `fourth0703` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth087_spec` (one example): `fourthTest j` passes for the rows `696` to `703`.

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

/-- The tests of the fourth differences of the row `696` pass on the stored numbers of the
rows `694`, `695`, `696`, `697`, `698`. -/
theorem fourth0696 :
    fourthInner entries0694 entries0695 entries0696 entries0697 entries0698 = true := by
  cega

/-- The tests of the fourth differences of the row `697` pass on the stored numbers of the
rows `695`, `696`, `697`, `698`, `699`. -/
theorem fourth0697 :
    fourthInner entries0695 entries0696 entries0697 entries0698 entries0699 = true := by
  cega

/-- The tests of the fourth differences of the row `698` pass on the stored numbers of the
rows `696`, `697`, `698`, `699`, `700`. -/
theorem fourth0698 :
    fourthInner entries0696 entries0697 entries0698 entries0699 entries0700 = true := by
  cega

/-- The tests of the fourth differences of the row `699` pass on the stored numbers of the
rows `697`, `698`, `699`, `700`, `701`. -/
theorem fourth0699 :
    fourthInner entries0697 entries0698 entries0699 entries0700 entries0701 = true := by
  cega

/-- The tests of the fourth differences of the row `700` pass on the stored numbers of the
rows `698`, `699`, `700`, `701`, `702`. -/
theorem fourth0700 :
    fourthInner entries0698 entries0699 entries0700 entries0701 entries0702 = true := by
  cega

/-- The tests of the fourth differences of the row `701` pass on the stored numbers of the
rows `699`, `700`, `701`, `702`, `703`. -/
theorem fourth0701 :
    fourthInner entries0699 entries0700 entries0701 entries0702 entries0703 = true := by
  cega

/-- The tests of the fourth differences of the row `702` pass on the stored numbers of the
rows `700`, `701`, `702`, `703`, `704`. -/
theorem fourth0702 :
    fourthInner entries0700 entries0701 entries0702 entries0703 entries0704 = true := by
  cega

/-- The tests of the fourth differences of the row `703` pass on the stored numbers of the
rows `701`, `702`, `703`, `704`, `705`. -/
theorem fourth0703 :
    fourthInner entries0701 entries0702 entries0703 entries0704 entries0705 = true := by
  cega

/-- The test `fourthTest j` passes for `696 ≤ j ≤ 703`. -/
theorem fourth087_spec (j : ℕ) (ha : 696 ≤ j) (hb : j ≤ 703) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0694_eq entries0695_eq entries0696_eq entries0697_eq entries0698_eq
      fourth0696
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0695_eq entries0696_eq entries0697_eq entries0698_eq entries0699_eq
      fourth0697
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0696_eq entries0697_eq entries0698_eq entries0699_eq entries0700_eq
      fourth0698
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0697_eq entries0698_eq entries0699_eq entries0700_eq entries0701_eq
      fourth0699
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0698_eq entries0699_eq entries0700_eq entries0701_eq entries0702_eq
      fourth0700
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0699_eq entries0700_eq entries0701_eq entries0702_eq entries0703_eq
      fourth0701
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0700_eq entries0701_eq entries0702_eq entries0703_eq entries0704_eq
      fourth0702
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0701_eq entries0702_eq entries0703_eq entries0704_eq entries0705_eq
      fourth0703

end NavierStokes.Nonuniqueness.Exact.November.Strain
