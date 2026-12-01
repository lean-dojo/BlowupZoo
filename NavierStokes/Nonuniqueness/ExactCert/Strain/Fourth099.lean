/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries098
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries099
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries100
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth091

/-!
# The rows 792 to 799 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `792` to `799` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0792` to `fourth0799` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth099_spec` (one example): `fourthTest j` passes for the rows `792` to `799`.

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

/-- The tests of the fourth differences of the row `792` pass on the stored numbers of the
rows `790`, `791`, `792`, `793`, `794`. -/
theorem fourth0792 :
    fourthInner entries0790 entries0791 entries0792 entries0793 entries0794 = true := by
  cega

/-- The tests of the fourth differences of the row `793` pass on the stored numbers of the
rows `791`, `792`, `793`, `794`, `795`. -/
theorem fourth0793 :
    fourthInner entries0791 entries0792 entries0793 entries0794 entries0795 = true := by
  cega

/-- The tests of the fourth differences of the row `794` pass on the stored numbers of the
rows `792`, `793`, `794`, `795`, `796`. -/
theorem fourth0794 :
    fourthInner entries0792 entries0793 entries0794 entries0795 entries0796 = true := by
  cega

/-- The tests of the fourth differences of the row `795` pass on the stored numbers of the
rows `793`, `794`, `795`, `796`, `797`. -/
theorem fourth0795 :
    fourthInner entries0793 entries0794 entries0795 entries0796 entries0797 = true := by
  cega

/-- The tests of the fourth differences of the row `796` pass on the stored numbers of the
rows `794`, `795`, `796`, `797`, `798`. -/
theorem fourth0796 :
    fourthInner entries0794 entries0795 entries0796 entries0797 entries0798 = true := by
  cega

/-- The tests of the fourth differences of the row `797` pass on the stored numbers of the
rows `795`, `796`, `797`, `798`, `799`. -/
theorem fourth0797 :
    fourthInner entries0795 entries0796 entries0797 entries0798 entries0799 = true := by
  cega

/-- The tests of the fourth differences of the row `798` pass on the stored numbers of the
rows `796`, `797`, `798`, `799`, `800`. -/
theorem fourth0798 :
    fourthInner entries0796 entries0797 entries0798 entries0799 entries0800 = true := by
  cega

/-- The tests of the fourth differences of the row `799` pass on the stored numbers of the
rows `797`, `798`, `799`, `800`, `801`. -/
theorem fourth0799 :
    fourthInner entries0797 entries0798 entries0799 entries0800 entries0801 = true := by
  cega

/-- The test `fourthTest j` passes for `792 ≤ j ≤ 799`. -/
theorem fourth099_spec (j : ℕ) (ha : 792 ≤ j) (hb : j ≤ 799) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0790_eq entries0791_eq entries0792_eq entries0793_eq entries0794_eq
      fourth0792
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0791_eq entries0792_eq entries0793_eq entries0794_eq entries0795_eq
      fourth0793
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0792_eq entries0793_eq entries0794_eq entries0795_eq entries0796_eq
      fourth0794
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0793_eq entries0794_eq entries0795_eq entries0796_eq entries0797_eq
      fourth0795
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0794_eq entries0795_eq entries0796_eq entries0797_eq entries0798_eq
      fourth0796
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0795_eq entries0796_eq entries0797_eq entries0798_eq entries0799_eq
      fourth0797
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0796_eq entries0797_eq entries0798_eq entries0799_eq entries0800_eq
      fourth0798
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0797_eq entries0798_eq entries0799_eq entries0800_eq entries0801_eq
      fourth0799

end NavierStokes.Nonuniqueness.Exact.November.Strain
