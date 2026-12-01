/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries083
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries084
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries085
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth076

/-!
# The rows 672 to 679 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `672` to `679` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0672` to `fourth0679` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth084_spec` (one example): `fourthTest j` passes for the rows `672` to `679`.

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

/-- The tests of the fourth differences of the row `672` pass on the stored numbers of the
rows `670`, `671`, `672`, `673`, `674`. -/
theorem fourth0672 :
    fourthInner entries0670 entries0671 entries0672 entries0673 entries0674 = true := by
  cega

/-- The tests of the fourth differences of the row `673` pass on the stored numbers of the
rows `671`, `672`, `673`, `674`, `675`. -/
theorem fourth0673 :
    fourthInner entries0671 entries0672 entries0673 entries0674 entries0675 = true := by
  cega

/-- The tests of the fourth differences of the row `674` pass on the stored numbers of the
rows `672`, `673`, `674`, `675`, `676`. -/
theorem fourth0674 :
    fourthInner entries0672 entries0673 entries0674 entries0675 entries0676 = true := by
  cega

/-- The tests of the fourth differences of the row `675` pass on the stored numbers of the
rows `673`, `674`, `675`, `676`, `677`. -/
theorem fourth0675 :
    fourthInner entries0673 entries0674 entries0675 entries0676 entries0677 = true := by
  cega

/-- The tests of the fourth differences of the row `676` pass on the stored numbers of the
rows `674`, `675`, `676`, `677`, `678`. -/
theorem fourth0676 :
    fourthInner entries0674 entries0675 entries0676 entries0677 entries0678 = true := by
  cega

/-- The tests of the fourth differences of the row `677` pass on the stored numbers of the
rows `675`, `676`, `677`, `678`, `679`. -/
theorem fourth0677 :
    fourthInner entries0675 entries0676 entries0677 entries0678 entries0679 = true := by
  cega

/-- The tests of the fourth differences of the row `678` pass on the stored numbers of the
rows `676`, `677`, `678`, `679`, `680`. -/
theorem fourth0678 :
    fourthInner entries0676 entries0677 entries0678 entries0679 entries0680 = true := by
  cega

/-- The tests of the fourth differences of the row `679` pass on the stored numbers of the
rows `677`, `678`, `679`, `680`, `681`. -/
theorem fourth0679 :
    fourthInner entries0677 entries0678 entries0679 entries0680 entries0681 = true := by
  cega

/-- The test `fourthTest j` passes for `672 ≤ j ≤ 679`. -/
theorem fourth084_spec (j : ℕ) (ha : 672 ≤ j) (hb : j ≤ 679) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0670_eq entries0671_eq entries0672_eq entries0673_eq entries0674_eq
      fourth0672
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0671_eq entries0672_eq entries0673_eq entries0674_eq entries0675_eq
      fourth0673
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0672_eq entries0673_eq entries0674_eq entries0675_eq entries0676_eq
      fourth0674
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0673_eq entries0674_eq entries0675_eq entries0676_eq entries0677_eq
      fourth0675
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0674_eq entries0675_eq entries0676_eq entries0677_eq entries0678_eq
      fourth0676
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0675_eq entries0676_eq entries0677_eq entries0678_eq entries0679_eq
      fourth0677
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0676_eq entries0677_eq entries0678_eq entries0679_eq entries0680_eq
      fourth0678
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0677_eq entries0678_eq entries0679_eq entries0680_eq entries0681_eq
      fourth0679

end NavierStokes.Nonuniqueness.Exact.November.Strain
