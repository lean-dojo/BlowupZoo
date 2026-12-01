/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries095
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries096
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries097
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth088

/-!
# The rows 768 to 775 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `768` to `775` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0768` to `fourth0775` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth096_spec` (one example): `fourthTest j` passes for the rows `768` to `775`.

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

/-- The tests of the fourth differences of the row `768` pass on the stored numbers of the
rows `766`, `767`, `768`, `769`, `770`. -/
theorem fourth0768 :
    fourthInner entries0766 entries0767 entries0768 entries0769 entries0770 = true := by
  cega

/-- The tests of the fourth differences of the row `769` pass on the stored numbers of the
rows `767`, `768`, `769`, `770`, `771`. -/
theorem fourth0769 :
    fourthInner entries0767 entries0768 entries0769 entries0770 entries0771 = true := by
  cega

/-- The tests of the fourth differences of the row `770` pass on the stored numbers of the
rows `768`, `769`, `770`, `771`, `772`. -/
theorem fourth0770 :
    fourthInner entries0768 entries0769 entries0770 entries0771 entries0772 = true := by
  cega

/-- The tests of the fourth differences of the row `771` pass on the stored numbers of the
rows `769`, `770`, `771`, `772`, `773`. -/
theorem fourth0771 :
    fourthInner entries0769 entries0770 entries0771 entries0772 entries0773 = true := by
  cega

/-- The tests of the fourth differences of the row `772` pass on the stored numbers of the
rows `770`, `771`, `772`, `773`, `774`. -/
theorem fourth0772 :
    fourthInner entries0770 entries0771 entries0772 entries0773 entries0774 = true := by
  cega

/-- The tests of the fourth differences of the row `773` pass on the stored numbers of the
rows `771`, `772`, `773`, `774`, `775`. -/
theorem fourth0773 :
    fourthInner entries0771 entries0772 entries0773 entries0774 entries0775 = true := by
  cega

/-- The tests of the fourth differences of the row `774` pass on the stored numbers of the
rows `772`, `773`, `774`, `775`, `776`. -/
theorem fourth0774 :
    fourthInner entries0772 entries0773 entries0774 entries0775 entries0776 = true := by
  cega

/-- The tests of the fourth differences of the row `775` pass on the stored numbers of the
rows `773`, `774`, `775`, `776`, `777`. -/
theorem fourth0775 :
    fourthInner entries0773 entries0774 entries0775 entries0776 entries0777 = true := by
  cega

/-- The test `fourthTest j` passes for `768 ≤ j ≤ 775`. -/
theorem fourth096_spec (j : ℕ) (ha : 768 ≤ j) (hb : j ≤ 775) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0766_eq entries0767_eq entries0768_eq entries0769_eq entries0770_eq
      fourth0768
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0767_eq entries0768_eq entries0769_eq entries0770_eq entries0771_eq
      fourth0769
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0768_eq entries0769_eq entries0770_eq entries0771_eq entries0772_eq
      fourth0770
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0769_eq entries0770_eq entries0771_eq entries0772_eq entries0773_eq
      fourth0771
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0770_eq entries0771_eq entries0772_eq entries0773_eq entries0774_eq
      fourth0772
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0771_eq entries0772_eq entries0773_eq entries0774_eq entries0775_eq
      fourth0773
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0772_eq entries0773_eq entries0774_eq entries0775_eq entries0776_eq
      fourth0774
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0773_eq entries0774_eq entries0775_eq entries0776_eq entries0777_eq
      fourth0775

end NavierStokes.Nonuniqueness.Exact.November.Strain
