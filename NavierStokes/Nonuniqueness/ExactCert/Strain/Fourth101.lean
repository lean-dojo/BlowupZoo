/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries100
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries101
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries102
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth093

/-!
# The rows 808 to 815 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `808` to `815` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0808` to `fourth0815` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth101_spec` (one example): `fourthTest j` passes for the rows `808` to `815`.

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

/-- The tests of the fourth differences of the row `808` pass on the stored numbers of the
rows `806`, `807`, `808`, `809`, `810`. -/
theorem fourth0808 :
    fourthInner entries0806 entries0807 entries0808 entries0809 entries0810 = true := by
  cega

/-- The tests of the fourth differences of the row `809` pass on the stored numbers of the
rows `807`, `808`, `809`, `810`, `811`. -/
theorem fourth0809 :
    fourthInner entries0807 entries0808 entries0809 entries0810 entries0811 = true := by
  cega

/-- The tests of the fourth differences of the row `810` pass on the stored numbers of the
rows `808`, `809`, `810`, `811`, `812`. -/
theorem fourth0810 :
    fourthInner entries0808 entries0809 entries0810 entries0811 entries0812 = true := by
  cega

/-- The tests of the fourth differences of the row `811` pass on the stored numbers of the
rows `809`, `810`, `811`, `812`, `813`. -/
theorem fourth0811 :
    fourthInner entries0809 entries0810 entries0811 entries0812 entries0813 = true := by
  cega

/-- The tests of the fourth differences of the row `812` pass on the stored numbers of the
rows `810`, `811`, `812`, `813`, `814`. -/
theorem fourth0812 :
    fourthInner entries0810 entries0811 entries0812 entries0813 entries0814 = true := by
  cega

/-- The tests of the fourth differences of the row `813` pass on the stored numbers of the
rows `811`, `812`, `813`, `814`, `815`. -/
theorem fourth0813 :
    fourthInner entries0811 entries0812 entries0813 entries0814 entries0815 = true := by
  cega

/-- The tests of the fourth differences of the row `814` pass on the stored numbers of the
rows `812`, `813`, `814`, `815`, `816`. -/
theorem fourth0814 :
    fourthInner entries0812 entries0813 entries0814 entries0815 entries0816 = true := by
  cega

/-- The tests of the fourth differences of the row `815` pass on the stored numbers of the
rows `813`, `814`, `815`, `816`, `817`. -/
theorem fourth0815 :
    fourthInner entries0813 entries0814 entries0815 entries0816 entries0817 = true := by
  cega

/-- The test `fourthTest j` passes for `808 ≤ j ≤ 815`. -/
theorem fourth101_spec (j : ℕ) (ha : 808 ≤ j) (hb : j ≤ 815) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0806_eq entries0807_eq entries0808_eq entries0809_eq entries0810_eq
      fourth0808
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0807_eq entries0808_eq entries0809_eq entries0810_eq entries0811_eq
      fourth0809
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0808_eq entries0809_eq entries0810_eq entries0811_eq entries0812_eq
      fourth0810
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0809_eq entries0810_eq entries0811_eq entries0812_eq entries0813_eq
      fourth0811
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0810_eq entries0811_eq entries0812_eq entries0813_eq entries0814_eq
      fourth0812
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0811_eq entries0812_eq entries0813_eq entries0814_eq entries0815_eq
      fourth0813
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0812_eq entries0813_eq entries0814_eq entries0815_eq entries0816_eq
      fourth0814
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0813_eq entries0814_eq entries0815_eq entries0816_eq entries0817_eq
      fourth0815

end NavierStokes.Nonuniqueness.Exact.November.Strain
