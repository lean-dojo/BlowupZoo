/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries102
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries103
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries104
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth095

/-!
# The rows 824 to 831 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `824` to `831` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0824` to `fourth0831` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth103_spec` (one example): `fourthTest j` passes for the rows `824` to `831`.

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

/-- The tests of the fourth differences of the row `824` pass on the stored numbers of the
rows `822`, `823`, `824`, `825`, `826`. -/
theorem fourth0824 :
    fourthInner entries0822 entries0823 entries0824 entries0825 entries0826 = true := by
  cega

/-- The tests of the fourth differences of the row `825` pass on the stored numbers of the
rows `823`, `824`, `825`, `826`, `827`. -/
theorem fourth0825 :
    fourthInner entries0823 entries0824 entries0825 entries0826 entries0827 = true := by
  cega

/-- The tests of the fourth differences of the row `826` pass on the stored numbers of the
rows `824`, `825`, `826`, `827`, `828`. -/
theorem fourth0826 :
    fourthInner entries0824 entries0825 entries0826 entries0827 entries0828 = true := by
  cega

/-- The tests of the fourth differences of the row `827` pass on the stored numbers of the
rows `825`, `826`, `827`, `828`, `829`. -/
theorem fourth0827 :
    fourthInner entries0825 entries0826 entries0827 entries0828 entries0829 = true := by
  cega

/-- The tests of the fourth differences of the row `828` pass on the stored numbers of the
rows `826`, `827`, `828`, `829`, `830`. -/
theorem fourth0828 :
    fourthInner entries0826 entries0827 entries0828 entries0829 entries0830 = true := by
  cega

/-- The tests of the fourth differences of the row `829` pass on the stored numbers of the
rows `827`, `828`, `829`, `830`, `831`. -/
theorem fourth0829 :
    fourthInner entries0827 entries0828 entries0829 entries0830 entries0831 = true := by
  cega

/-- The tests of the fourth differences of the row `830` pass on the stored numbers of the
rows `828`, `829`, `830`, `831`, `832`. -/
theorem fourth0830 :
    fourthInner entries0828 entries0829 entries0830 entries0831 entries0832 = true := by
  cega

/-- The tests of the fourth differences of the row `831` pass on the stored numbers of the
rows `829`, `830`, `831`, `832`, `833`. -/
theorem fourth0831 :
    fourthInner entries0829 entries0830 entries0831 entries0832 entries0833 = true := by
  cega

/-- The test `fourthTest j` passes for `824 ≤ j ≤ 831`. -/
theorem fourth103_spec (j : ℕ) (ha : 824 ≤ j) (hb : j ≤ 831) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0822_eq entries0823_eq entries0824_eq entries0825_eq entries0826_eq
      fourth0824
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0823_eq entries0824_eq entries0825_eq entries0826_eq entries0827_eq
      fourth0825
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0824_eq entries0825_eq entries0826_eq entries0827_eq entries0828_eq
      fourth0826
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0825_eq entries0826_eq entries0827_eq entries0828_eq entries0829_eq
      fourth0827
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0826_eq entries0827_eq entries0828_eq entries0829_eq entries0830_eq
      fourth0828
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0827_eq entries0828_eq entries0829_eq entries0830_eq entries0831_eq
      fourth0829
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0828_eq entries0829_eq entries0830_eq entries0831_eq entries0832_eq
      fourth0830
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0829_eq entries0830_eq entries0831_eq entries0832_eq entries0833_eq
      fourth0831

end NavierStokes.Nonuniqueness.Exact.November.Strain
