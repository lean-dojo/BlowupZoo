/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries101
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries102
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries103
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth094

/-!
# The rows 816 to 823 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `816` to `823` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0816` to `fourth0823` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth102_spec` (one example): `fourthTest j` passes for the rows `816` to `823`.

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

/-- The tests of the fourth differences of the row `816` pass on the stored numbers of the
rows `814`, `815`, `816`, `817`, `818`. -/
theorem fourth0816 :
    fourthInner entries0814 entries0815 entries0816 entries0817 entries0818 = true := by
  cega

/-- The tests of the fourth differences of the row `817` pass on the stored numbers of the
rows `815`, `816`, `817`, `818`, `819`. -/
theorem fourth0817 :
    fourthInner entries0815 entries0816 entries0817 entries0818 entries0819 = true := by
  cega

/-- The tests of the fourth differences of the row `818` pass on the stored numbers of the
rows `816`, `817`, `818`, `819`, `820`. -/
theorem fourth0818 :
    fourthInner entries0816 entries0817 entries0818 entries0819 entries0820 = true := by
  cega

/-- The tests of the fourth differences of the row `819` pass on the stored numbers of the
rows `817`, `818`, `819`, `820`, `821`. -/
theorem fourth0819 :
    fourthInner entries0817 entries0818 entries0819 entries0820 entries0821 = true := by
  cega

/-- The tests of the fourth differences of the row `820` pass on the stored numbers of the
rows `818`, `819`, `820`, `821`, `822`. -/
theorem fourth0820 :
    fourthInner entries0818 entries0819 entries0820 entries0821 entries0822 = true := by
  cega

/-- The tests of the fourth differences of the row `821` pass on the stored numbers of the
rows `819`, `820`, `821`, `822`, `823`. -/
theorem fourth0821 :
    fourthInner entries0819 entries0820 entries0821 entries0822 entries0823 = true := by
  cega

/-- The tests of the fourth differences of the row `822` pass on the stored numbers of the
rows `820`, `821`, `822`, `823`, `824`. -/
theorem fourth0822 :
    fourthInner entries0820 entries0821 entries0822 entries0823 entries0824 = true := by
  cega

/-- The tests of the fourth differences of the row `823` pass on the stored numbers of the
rows `821`, `822`, `823`, `824`, `825`. -/
theorem fourth0823 :
    fourthInner entries0821 entries0822 entries0823 entries0824 entries0825 = true := by
  cega

/-- The test `fourthTest j` passes for `816 ≤ j ≤ 823`. -/
theorem fourth102_spec (j : ℕ) (ha : 816 ≤ j) (hb : j ≤ 823) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0814_eq entries0815_eq entries0816_eq entries0817_eq entries0818_eq
      fourth0816
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0815_eq entries0816_eq entries0817_eq entries0818_eq entries0819_eq
      fourth0817
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0816_eq entries0817_eq entries0818_eq entries0819_eq entries0820_eq
      fourth0818
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0817_eq entries0818_eq entries0819_eq entries0820_eq entries0821_eq
      fourth0819
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0818_eq entries0819_eq entries0820_eq entries0821_eq entries0822_eq
      fourth0820
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0819_eq entries0820_eq entries0821_eq entries0822_eq entries0823_eq
      fourth0821
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0820_eq entries0821_eq entries0822_eq entries0823_eq entries0824_eq
      fourth0822
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0821_eq entries0822_eq entries0823_eq entries0824_eq entries0825_eq
      fourth0823

end NavierStokes.Nonuniqueness.Exact.November.Strain
