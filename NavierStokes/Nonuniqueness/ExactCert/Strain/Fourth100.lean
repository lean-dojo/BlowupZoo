/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries099
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries100
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries101
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth092

/-!
# The rows 800 to 807 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `800` to `807` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0800` to `fourth0807` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth100_spec` (one example): `fourthTest j` passes for the rows `800` to `807`.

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

/-- The tests of the fourth differences of the row `800` pass on the stored numbers of the
rows `798`, `799`, `800`, `801`, `802`. -/
theorem fourth0800 :
    fourthInner entries0798 entries0799 entries0800 entries0801 entries0802 = true := by
  cega

/-- The tests of the fourth differences of the row `801` pass on the stored numbers of the
rows `799`, `800`, `801`, `802`, `803`. -/
theorem fourth0801 :
    fourthInner entries0799 entries0800 entries0801 entries0802 entries0803 = true := by
  cega

/-- The tests of the fourth differences of the row `802` pass on the stored numbers of the
rows `800`, `801`, `802`, `803`, `804`. -/
theorem fourth0802 :
    fourthInner entries0800 entries0801 entries0802 entries0803 entries0804 = true := by
  cega

/-- The tests of the fourth differences of the row `803` pass on the stored numbers of the
rows `801`, `802`, `803`, `804`, `805`. -/
theorem fourth0803 :
    fourthInner entries0801 entries0802 entries0803 entries0804 entries0805 = true := by
  cega

/-- The tests of the fourth differences of the row `804` pass on the stored numbers of the
rows `802`, `803`, `804`, `805`, `806`. -/
theorem fourth0804 :
    fourthInner entries0802 entries0803 entries0804 entries0805 entries0806 = true := by
  cega

/-- The tests of the fourth differences of the row `805` pass on the stored numbers of the
rows `803`, `804`, `805`, `806`, `807`. -/
theorem fourth0805 :
    fourthInner entries0803 entries0804 entries0805 entries0806 entries0807 = true := by
  cega

/-- The tests of the fourth differences of the row `806` pass on the stored numbers of the
rows `804`, `805`, `806`, `807`, `808`. -/
theorem fourth0806 :
    fourthInner entries0804 entries0805 entries0806 entries0807 entries0808 = true := by
  cega

/-- The tests of the fourth differences of the row `807` pass on the stored numbers of the
rows `805`, `806`, `807`, `808`, `809`. -/
theorem fourth0807 :
    fourthInner entries0805 entries0806 entries0807 entries0808 entries0809 = true := by
  cega

/-- The test `fourthTest j` passes for `800 ≤ j ≤ 807`. -/
theorem fourth100_spec (j : ℕ) (ha : 800 ≤ j) (hb : j ≤ 807) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0798_eq entries0799_eq entries0800_eq entries0801_eq entries0802_eq
      fourth0800
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0799_eq entries0800_eq entries0801_eq entries0802_eq entries0803_eq
      fourth0801
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0800_eq entries0801_eq entries0802_eq entries0803_eq entries0804_eq
      fourth0802
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0801_eq entries0802_eq entries0803_eq entries0804_eq entries0805_eq
      fourth0803
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0802_eq entries0803_eq entries0804_eq entries0805_eq entries0806_eq
      fourth0804
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0803_eq entries0804_eq entries0805_eq entries0806_eq entries0807_eq
      fourth0805
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0804_eq entries0805_eq entries0806_eq entries0807_eq entries0808_eq
      fourth0806
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0805_eq entries0806_eq entries0807_eq entries0808_eq entries0809_eq
      fourth0807

end NavierStokes.Nonuniqueness.Exact.November.Strain
