/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries078
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries079
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries080
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth071

/-!
# The rows 632 to 639 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `632` to `639` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0632` to `fourth0639` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth079_spec` (one example): `fourthTest j` passes for the rows `632` to `639`.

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

/-- The tests of the fourth differences of the row `632` pass on the stored numbers of the
rows `630`, `631`, `632`, `633`, `634`. -/
theorem fourth0632 :
    fourthInner entries0630 entries0631 entries0632 entries0633 entries0634 = true := by
  cega

/-- The tests of the fourth differences of the row `633` pass on the stored numbers of the
rows `631`, `632`, `633`, `634`, `635`. -/
theorem fourth0633 :
    fourthInner entries0631 entries0632 entries0633 entries0634 entries0635 = true := by
  cega

/-- The tests of the fourth differences of the row `634` pass on the stored numbers of the
rows `632`, `633`, `634`, `635`, `636`. -/
theorem fourth0634 :
    fourthInner entries0632 entries0633 entries0634 entries0635 entries0636 = true := by
  cega

/-- The tests of the fourth differences of the row `635` pass on the stored numbers of the
rows `633`, `634`, `635`, `636`, `637`. -/
theorem fourth0635 :
    fourthInner entries0633 entries0634 entries0635 entries0636 entries0637 = true := by
  cega

/-- The tests of the fourth differences of the row `636` pass on the stored numbers of the
rows `634`, `635`, `636`, `637`, `638`. -/
theorem fourth0636 :
    fourthInner entries0634 entries0635 entries0636 entries0637 entries0638 = true := by
  cega

/-- The tests of the fourth differences of the row `637` pass on the stored numbers of the
rows `635`, `636`, `637`, `638`, `639`. -/
theorem fourth0637 :
    fourthInner entries0635 entries0636 entries0637 entries0638 entries0639 = true := by
  cega

/-- The tests of the fourth differences of the row `638` pass on the stored numbers of the
rows `636`, `637`, `638`, `639`, `640`. -/
theorem fourth0638 :
    fourthInner entries0636 entries0637 entries0638 entries0639 entries0640 = true := by
  cega

/-- The tests of the fourth differences of the row `639` pass on the stored numbers of the
rows `637`, `638`, `639`, `640`, `641`. -/
theorem fourth0639 :
    fourthInner entries0637 entries0638 entries0639 entries0640 entries0641 = true := by
  cega

/-- The test `fourthTest j` passes for `632 ≤ j ≤ 639`. -/
theorem fourth079_spec (j : ℕ) (ha : 632 ≤ j) (hb : j ≤ 639) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0630_eq entries0631_eq entries0632_eq entries0633_eq entries0634_eq
      fourth0632
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0631_eq entries0632_eq entries0633_eq entries0634_eq entries0635_eq
      fourth0633
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0632_eq entries0633_eq entries0634_eq entries0635_eq entries0636_eq
      fourth0634
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0633_eq entries0634_eq entries0635_eq entries0636_eq entries0637_eq
      fourth0635
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0634_eq entries0635_eq entries0636_eq entries0637_eq entries0638_eq
      fourth0636
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0635_eq entries0636_eq entries0637_eq entries0638_eq entries0639_eq
      fourth0637
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0636_eq entries0637_eq entries0638_eq entries0639_eq entries0640_eq
      fourth0638
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0637_eq entries0638_eq entries0639_eq entries0640_eq entries0641_eq
      fourth0639

end NavierStokes.Nonuniqueness.Exact.November.Strain
