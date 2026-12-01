/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries092
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries093
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries094
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth085

/-!
# The rows 744 to 751 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `744` to `751` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0744` to `fourth0751` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth093_spec` (one example): `fourthTest j` passes for the rows `744` to `751`.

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

/-- The tests of the fourth differences of the row `744` pass on the stored numbers of the
rows `742`, `743`, `744`, `745`, `746`. -/
theorem fourth0744 :
    fourthInner entries0742 entries0743 entries0744 entries0745 entries0746 = true := by
  cega

/-- The tests of the fourth differences of the row `745` pass on the stored numbers of the
rows `743`, `744`, `745`, `746`, `747`. -/
theorem fourth0745 :
    fourthInner entries0743 entries0744 entries0745 entries0746 entries0747 = true := by
  cega

/-- The tests of the fourth differences of the row `746` pass on the stored numbers of the
rows `744`, `745`, `746`, `747`, `748`. -/
theorem fourth0746 :
    fourthInner entries0744 entries0745 entries0746 entries0747 entries0748 = true := by
  cega

/-- The tests of the fourth differences of the row `747` pass on the stored numbers of the
rows `745`, `746`, `747`, `748`, `749`. -/
theorem fourth0747 :
    fourthInner entries0745 entries0746 entries0747 entries0748 entries0749 = true := by
  cega

/-- The tests of the fourth differences of the row `748` pass on the stored numbers of the
rows `746`, `747`, `748`, `749`, `750`. -/
theorem fourth0748 :
    fourthInner entries0746 entries0747 entries0748 entries0749 entries0750 = true := by
  cega

/-- The tests of the fourth differences of the row `749` pass on the stored numbers of the
rows `747`, `748`, `749`, `750`, `751`. -/
theorem fourth0749 :
    fourthInner entries0747 entries0748 entries0749 entries0750 entries0751 = true := by
  cega

/-- The tests of the fourth differences of the row `750` pass on the stored numbers of the
rows `748`, `749`, `750`, `751`, `752`. -/
theorem fourth0750 :
    fourthInner entries0748 entries0749 entries0750 entries0751 entries0752 = true := by
  cega

/-- The tests of the fourth differences of the row `751` pass on the stored numbers of the
rows `749`, `750`, `751`, `752`, `753`. -/
theorem fourth0751 :
    fourthInner entries0749 entries0750 entries0751 entries0752 entries0753 = true := by
  cega

/-- The test `fourthTest j` passes for `744 ≤ j ≤ 751`. -/
theorem fourth093_spec (j : ℕ) (ha : 744 ≤ j) (hb : j ≤ 751) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0742_eq entries0743_eq entries0744_eq entries0745_eq entries0746_eq
      fourth0744
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0743_eq entries0744_eq entries0745_eq entries0746_eq entries0747_eq
      fourth0745
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0744_eq entries0745_eq entries0746_eq entries0747_eq entries0748_eq
      fourth0746
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0745_eq entries0746_eq entries0747_eq entries0748_eq entries0749_eq
      fourth0747
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0746_eq entries0747_eq entries0748_eq entries0749_eq entries0750_eq
      fourth0748
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0747_eq entries0748_eq entries0749_eq entries0750_eq entries0751_eq
      fourth0749
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0748_eq entries0749_eq entries0750_eq entries0751_eq entries0752_eq
      fourth0750
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0749_eq entries0750_eq entries0751_eq entries0752_eq entries0753_eq
      fourth0751

end NavierStokes.Nonuniqueness.Exact.November.Strain
