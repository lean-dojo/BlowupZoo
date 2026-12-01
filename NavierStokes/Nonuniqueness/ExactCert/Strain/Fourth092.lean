/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries091
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries092
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries093
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth084

/-!
# The rows 736 to 743 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `736` to `743` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0736` to `fourth0743` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth092_spec` (one example): `fourthTest j` passes for the rows `736` to `743`.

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

/-- The tests of the fourth differences of the row `736` pass on the stored numbers of the
rows `734`, `735`, `736`, `737`, `738`. -/
theorem fourth0736 :
    fourthInner entries0734 entries0735 entries0736 entries0737 entries0738 = true := by
  cega

/-- The tests of the fourth differences of the row `737` pass on the stored numbers of the
rows `735`, `736`, `737`, `738`, `739`. -/
theorem fourth0737 :
    fourthInner entries0735 entries0736 entries0737 entries0738 entries0739 = true := by
  cega

/-- The tests of the fourth differences of the row `738` pass on the stored numbers of the
rows `736`, `737`, `738`, `739`, `740`. -/
theorem fourth0738 :
    fourthInner entries0736 entries0737 entries0738 entries0739 entries0740 = true := by
  cega

/-- The tests of the fourth differences of the row `739` pass on the stored numbers of the
rows `737`, `738`, `739`, `740`, `741`. -/
theorem fourth0739 :
    fourthInner entries0737 entries0738 entries0739 entries0740 entries0741 = true := by
  cega

/-- The tests of the fourth differences of the row `740` pass on the stored numbers of the
rows `738`, `739`, `740`, `741`, `742`. -/
theorem fourth0740 :
    fourthInner entries0738 entries0739 entries0740 entries0741 entries0742 = true := by
  cega

/-- The tests of the fourth differences of the row `741` pass on the stored numbers of the
rows `739`, `740`, `741`, `742`, `743`. -/
theorem fourth0741 :
    fourthInner entries0739 entries0740 entries0741 entries0742 entries0743 = true := by
  cega

/-- The tests of the fourth differences of the row `742` pass on the stored numbers of the
rows `740`, `741`, `742`, `743`, `744`. -/
theorem fourth0742 :
    fourthInner entries0740 entries0741 entries0742 entries0743 entries0744 = true := by
  cega

/-- The tests of the fourth differences of the row `743` pass on the stored numbers of the
rows `741`, `742`, `743`, `744`, `745`. -/
theorem fourth0743 :
    fourthInner entries0741 entries0742 entries0743 entries0744 entries0745 = true := by
  cega

/-- The test `fourthTest j` passes for `736 ≤ j ≤ 743`. -/
theorem fourth092_spec (j : ℕ) (ha : 736 ≤ j) (hb : j ≤ 743) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0734_eq entries0735_eq entries0736_eq entries0737_eq entries0738_eq
      fourth0736
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0735_eq entries0736_eq entries0737_eq entries0738_eq entries0739_eq
      fourth0737
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0736_eq entries0737_eq entries0738_eq entries0739_eq entries0740_eq
      fourth0738
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0737_eq entries0738_eq entries0739_eq entries0740_eq entries0741_eq
      fourth0739
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0738_eq entries0739_eq entries0740_eq entries0741_eq entries0742_eq
      fourth0740
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0739_eq entries0740_eq entries0741_eq entries0742_eq entries0743_eq
      fourth0741
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0740_eq entries0741_eq entries0742_eq entries0743_eq entries0744_eq
      fourth0742
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0741_eq entries0742_eq entries0743_eq entries0744_eq entries0745_eq
      fourth0743

end NavierStokes.Nonuniqueness.Exact.November.Strain
