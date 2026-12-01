/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries097
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries098
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries099
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth090

/-!
# The rows 784 to 791 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `784` to `791` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0784` to `fourth0791` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth098_spec` (one example): `fourthTest j` passes for the rows `784` to `791`.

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

/-- The tests of the fourth differences of the row `784` pass on the stored numbers of the
rows `782`, `783`, `784`, `785`, `786`. -/
theorem fourth0784 :
    fourthInner entries0782 entries0783 entries0784 entries0785 entries0786 = true := by
  cega

/-- The tests of the fourth differences of the row `785` pass on the stored numbers of the
rows `783`, `784`, `785`, `786`, `787`. -/
theorem fourth0785 :
    fourthInner entries0783 entries0784 entries0785 entries0786 entries0787 = true := by
  cega

/-- The tests of the fourth differences of the row `786` pass on the stored numbers of the
rows `784`, `785`, `786`, `787`, `788`. -/
theorem fourth0786 :
    fourthInner entries0784 entries0785 entries0786 entries0787 entries0788 = true := by
  cega

/-- The tests of the fourth differences of the row `787` pass on the stored numbers of the
rows `785`, `786`, `787`, `788`, `789`. -/
theorem fourth0787 :
    fourthInner entries0785 entries0786 entries0787 entries0788 entries0789 = true := by
  cega

/-- The tests of the fourth differences of the row `788` pass on the stored numbers of the
rows `786`, `787`, `788`, `789`, `790`. -/
theorem fourth0788 :
    fourthInner entries0786 entries0787 entries0788 entries0789 entries0790 = true := by
  cega

/-- The tests of the fourth differences of the row `789` pass on the stored numbers of the
rows `787`, `788`, `789`, `790`, `791`. -/
theorem fourth0789 :
    fourthInner entries0787 entries0788 entries0789 entries0790 entries0791 = true := by
  cega

/-- The tests of the fourth differences of the row `790` pass on the stored numbers of the
rows `788`, `789`, `790`, `791`, `792`. -/
theorem fourth0790 :
    fourthInner entries0788 entries0789 entries0790 entries0791 entries0792 = true := by
  cega

/-- The tests of the fourth differences of the row `791` pass on the stored numbers of the
rows `789`, `790`, `791`, `792`, `793`. -/
theorem fourth0791 :
    fourthInner entries0789 entries0790 entries0791 entries0792 entries0793 = true := by
  cega

/-- The test `fourthTest j` passes for `784 ≤ j ≤ 791`. -/
theorem fourth098_spec (j : ℕ) (ha : 784 ≤ j) (hb : j ≤ 791) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0782_eq entries0783_eq entries0784_eq entries0785_eq entries0786_eq
      fourth0784
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0783_eq entries0784_eq entries0785_eq entries0786_eq entries0787_eq
      fourth0785
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0784_eq entries0785_eq entries0786_eq entries0787_eq entries0788_eq
      fourth0786
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0785_eq entries0786_eq entries0787_eq entries0788_eq entries0789_eq
      fourth0787
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0786_eq entries0787_eq entries0788_eq entries0789_eq entries0790_eq
      fourth0788
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0787_eq entries0788_eq entries0789_eq entries0790_eq entries0791_eq
      fourth0789
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0788_eq entries0789_eq entries0790_eq entries0791_eq entries0792_eq
      fourth0790
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0789_eq entries0790_eq entries0791_eq entries0792_eq entries0793_eq
      fourth0791

end NavierStokes.Nonuniqueness.Exact.November.Strain
