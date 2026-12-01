/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries080
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries081
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries082
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth073

/-!
# The rows 648 to 655 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `648` to `655` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0648` to `fourth0655` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth081_spec` (one example): `fourthTest j` passes for the rows `648` to `655`.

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

/-- The tests of the fourth differences of the row `648` pass on the stored numbers of the
rows `646`, `647`, `648`, `649`, `650`. -/
theorem fourth0648 :
    fourthInner entries0646 entries0647 entries0648 entries0649 entries0650 = true := by
  cega

/-- The tests of the fourth differences of the row `649` pass on the stored numbers of the
rows `647`, `648`, `649`, `650`, `651`. -/
theorem fourth0649 :
    fourthInner entries0647 entries0648 entries0649 entries0650 entries0651 = true := by
  cega

/-- The tests of the fourth differences of the row `650` pass on the stored numbers of the
rows `648`, `649`, `650`, `651`, `652`. -/
theorem fourth0650 :
    fourthInner entries0648 entries0649 entries0650 entries0651 entries0652 = true := by
  cega

/-- The tests of the fourth differences of the row `651` pass on the stored numbers of the
rows `649`, `650`, `651`, `652`, `653`. -/
theorem fourth0651 :
    fourthInner entries0649 entries0650 entries0651 entries0652 entries0653 = true := by
  cega

/-- The tests of the fourth differences of the row `652` pass on the stored numbers of the
rows `650`, `651`, `652`, `653`, `654`. -/
theorem fourth0652 :
    fourthInner entries0650 entries0651 entries0652 entries0653 entries0654 = true := by
  cega

/-- The tests of the fourth differences of the row `653` pass on the stored numbers of the
rows `651`, `652`, `653`, `654`, `655`. -/
theorem fourth0653 :
    fourthInner entries0651 entries0652 entries0653 entries0654 entries0655 = true := by
  cega

/-- The tests of the fourth differences of the row `654` pass on the stored numbers of the
rows `652`, `653`, `654`, `655`, `656`. -/
theorem fourth0654 :
    fourthInner entries0652 entries0653 entries0654 entries0655 entries0656 = true := by
  cega

/-- The tests of the fourth differences of the row `655` pass on the stored numbers of the
rows `653`, `654`, `655`, `656`, `657`. -/
theorem fourth0655 :
    fourthInner entries0653 entries0654 entries0655 entries0656 entries0657 = true := by
  cega

/-- The test `fourthTest j` passes for `648 ≤ j ≤ 655`. -/
theorem fourth081_spec (j : ℕ) (ha : 648 ≤ j) (hb : j ≤ 655) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0646_eq entries0647_eq entries0648_eq entries0649_eq entries0650_eq
      fourth0648
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0647_eq entries0648_eq entries0649_eq entries0650_eq entries0651_eq
      fourth0649
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0648_eq entries0649_eq entries0650_eq entries0651_eq entries0652_eq
      fourth0650
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0649_eq entries0650_eq entries0651_eq entries0652_eq entries0653_eq
      fourth0651
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0650_eq entries0651_eq entries0652_eq entries0653_eq entries0654_eq
      fourth0652
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0651_eq entries0652_eq entries0653_eq entries0654_eq entries0655_eq
      fourth0653
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0652_eq entries0653_eq entries0654_eq entries0655_eq entries0656_eq
      fourth0654
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0653_eq entries0654_eq entries0655_eq entries0656_eq entries0657_eq
      fourth0655

end NavierStokes.Nonuniqueness.Exact.November.Strain
