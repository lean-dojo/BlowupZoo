/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries103
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries104
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries105
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth096

/-!
# The rows 832 to 839 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `832` to `839` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0832` to `fourth0839` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth104_spec` (one example): `fourthTest j` passes for the rows `832` to `839`.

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

/-- The tests of the fourth differences of the row `832` pass on the stored numbers of the
rows `830`, `831`, `832`, `833`, `834`. -/
theorem fourth0832 :
    fourthInner entries0830 entries0831 entries0832 entries0833 entries0834 = true := by
  cega

/-- The tests of the fourth differences of the row `833` pass on the stored numbers of the
rows `831`, `832`, `833`, `834`, `835`. -/
theorem fourth0833 :
    fourthInner entries0831 entries0832 entries0833 entries0834 entries0835 = true := by
  cega

/-- The tests of the fourth differences of the row `834` pass on the stored numbers of the
rows `832`, `833`, `834`, `835`, `836`. -/
theorem fourth0834 :
    fourthInner entries0832 entries0833 entries0834 entries0835 entries0836 = true := by
  cega

/-- The tests of the fourth differences of the row `835` pass on the stored numbers of the
rows `833`, `834`, `835`, `836`, `837`. -/
theorem fourth0835 :
    fourthInner entries0833 entries0834 entries0835 entries0836 entries0837 = true := by
  cega

/-- The tests of the fourth differences of the row `836` pass on the stored numbers of the
rows `834`, `835`, `836`, `837`, `838`. -/
theorem fourth0836 :
    fourthInner entries0834 entries0835 entries0836 entries0837 entries0838 = true := by
  cega

/-- The tests of the fourth differences of the row `837` pass on the stored numbers of the
rows `835`, `836`, `837`, `838`, `839`. -/
theorem fourth0837 :
    fourthInner entries0835 entries0836 entries0837 entries0838 entries0839 = true := by
  cega

/-- The tests of the fourth differences of the row `838` pass on the stored numbers of the
rows `836`, `837`, `838`, `839`, `840`. -/
theorem fourth0838 :
    fourthInner entries0836 entries0837 entries0838 entries0839 entries0840 = true := by
  cega

/-- The tests of the fourth differences of the row `839` pass on the stored numbers of the
rows `837`, `838`, `839`, `840`, `841`. -/
theorem fourth0839 :
    fourthInner entries0837 entries0838 entries0839 entries0840 entries0841 = true := by
  cega

/-- The test `fourthTest j` passes for `832 ≤ j ≤ 839`. -/
theorem fourth104_spec (j : ℕ) (ha : 832 ≤ j) (hb : j ≤ 839) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0830_eq entries0831_eq entries0832_eq entries0833_eq entries0834_eq
      fourth0832
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0831_eq entries0832_eq entries0833_eq entries0834_eq entries0835_eq
      fourth0833
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0832_eq entries0833_eq entries0834_eq entries0835_eq entries0836_eq
      fourth0834
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0833_eq entries0834_eq entries0835_eq entries0836_eq entries0837_eq
      fourth0835
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0834_eq entries0835_eq entries0836_eq entries0837_eq entries0838_eq
      fourth0836
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0835_eq entries0836_eq entries0837_eq entries0838_eq entries0839_eq
      fourth0837
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0836_eq entries0837_eq entries0838_eq entries0839_eq entries0840_eq
      fourth0838
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0837_eq entries0838_eq entries0839_eq entries0840_eq entries0841_eq
      fourth0839

end NavierStokes.Nonuniqueness.Exact.November.Strain
