/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries073
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries074
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries075
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth066

/-!
# The rows 592 to 599 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `592` to `599` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0592` to `fourth0599` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth074_spec` (one example): `fourthTest j` passes for the rows `592` to `599`.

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

/-- The tests of the fourth differences of the row `592` pass on the stored numbers of the
rows `590`, `591`, `592`, `593`, `594`. -/
theorem fourth0592 :
    fourthInner entries0590 entries0591 entries0592 entries0593 entries0594 = true := by
  cega

/-- The tests of the fourth differences of the row `593` pass on the stored numbers of the
rows `591`, `592`, `593`, `594`, `595`. -/
theorem fourth0593 :
    fourthInner entries0591 entries0592 entries0593 entries0594 entries0595 = true := by
  cega

/-- The tests of the fourth differences of the row `594` pass on the stored numbers of the
rows `592`, `593`, `594`, `595`, `596`. -/
theorem fourth0594 :
    fourthInner entries0592 entries0593 entries0594 entries0595 entries0596 = true := by
  cega

/-- The tests of the fourth differences of the row `595` pass on the stored numbers of the
rows `593`, `594`, `595`, `596`, `597`. -/
theorem fourth0595 :
    fourthInner entries0593 entries0594 entries0595 entries0596 entries0597 = true := by
  cega

/-- The tests of the fourth differences of the row `596` pass on the stored numbers of the
rows `594`, `595`, `596`, `597`, `598`. -/
theorem fourth0596 :
    fourthInner entries0594 entries0595 entries0596 entries0597 entries0598 = true := by
  cega

/-- The tests of the fourth differences of the row `597` pass on the stored numbers of the
rows `595`, `596`, `597`, `598`, `599`. -/
theorem fourth0597 :
    fourthInner entries0595 entries0596 entries0597 entries0598 entries0599 = true := by
  cega

/-- The tests of the fourth differences of the row `598` pass on the stored numbers of the
rows `596`, `597`, `598`, `599`, `600`. -/
theorem fourth0598 :
    fourthInner entries0596 entries0597 entries0598 entries0599 entries0600 = true := by
  cega

/-- The tests of the fourth differences of the row `599` pass on the stored numbers of the
rows `597`, `598`, `599`, `600`, `601`. -/
theorem fourth0599 :
    fourthInner entries0597 entries0598 entries0599 entries0600 entries0601 = true := by
  cega

/-- The test `fourthTest j` passes for `592 ≤ j ≤ 599`. -/
theorem fourth074_spec (j : ℕ) (ha : 592 ≤ j) (hb : j ≤ 599) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0590_eq entries0591_eq entries0592_eq entries0593_eq entries0594_eq
      fourth0592
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0591_eq entries0592_eq entries0593_eq entries0594_eq entries0595_eq
      fourth0593
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0592_eq entries0593_eq entries0594_eq entries0595_eq entries0596_eq
      fourth0594
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0593_eq entries0594_eq entries0595_eq entries0596_eq entries0597_eq
      fourth0595
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0594_eq entries0595_eq entries0596_eq entries0597_eq entries0598_eq
      fourth0596
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0595_eq entries0596_eq entries0597_eq entries0598_eq entries0599_eq
      fourth0597
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0596_eq entries0597_eq entries0598_eq entries0599_eq entries0600_eq
      fourth0598
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0597_eq entries0598_eq entries0599_eq entries0600_eq entries0601_eq
      fourth0599

end NavierStokes.Nonuniqueness.Exact.November.Strain
