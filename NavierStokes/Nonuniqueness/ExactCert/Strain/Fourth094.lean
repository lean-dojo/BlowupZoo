/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries093
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries094
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries095
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth086

/-!
# The rows 752 to 759 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `752` to `759` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0752` to `fourth0759` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth094_spec` (one example): `fourthTest j` passes for the rows `752` to `759`.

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

/-- The tests of the fourth differences of the row `752` pass on the stored numbers of the
rows `750`, `751`, `752`, `753`, `754`. -/
theorem fourth0752 :
    fourthInner entries0750 entries0751 entries0752 entries0753 entries0754 = true := by
  cega

/-- The tests of the fourth differences of the row `753` pass on the stored numbers of the
rows `751`, `752`, `753`, `754`, `755`. -/
theorem fourth0753 :
    fourthInner entries0751 entries0752 entries0753 entries0754 entries0755 = true := by
  cega

/-- The tests of the fourth differences of the row `754` pass on the stored numbers of the
rows `752`, `753`, `754`, `755`, `756`. -/
theorem fourth0754 :
    fourthInner entries0752 entries0753 entries0754 entries0755 entries0756 = true := by
  cega

/-- The tests of the fourth differences of the row `755` pass on the stored numbers of the
rows `753`, `754`, `755`, `756`, `757`. -/
theorem fourth0755 :
    fourthInner entries0753 entries0754 entries0755 entries0756 entries0757 = true := by
  cega

/-- The tests of the fourth differences of the row `756` pass on the stored numbers of the
rows `754`, `755`, `756`, `757`, `758`. -/
theorem fourth0756 :
    fourthInner entries0754 entries0755 entries0756 entries0757 entries0758 = true := by
  cega

/-- The tests of the fourth differences of the row `757` pass on the stored numbers of the
rows `755`, `756`, `757`, `758`, `759`. -/
theorem fourth0757 :
    fourthInner entries0755 entries0756 entries0757 entries0758 entries0759 = true := by
  cega

/-- The tests of the fourth differences of the row `758` pass on the stored numbers of the
rows `756`, `757`, `758`, `759`, `760`. -/
theorem fourth0758 :
    fourthInner entries0756 entries0757 entries0758 entries0759 entries0760 = true := by
  cega

/-- The tests of the fourth differences of the row `759` pass on the stored numbers of the
rows `757`, `758`, `759`, `760`, `761`. -/
theorem fourth0759 :
    fourthInner entries0757 entries0758 entries0759 entries0760 entries0761 = true := by
  cega

/-- The test `fourthTest j` passes for `752 ≤ j ≤ 759`. -/
theorem fourth094_spec (j : ℕ) (ha : 752 ≤ j) (hb : j ≤ 759) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0750_eq entries0751_eq entries0752_eq entries0753_eq entries0754_eq
      fourth0752
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0751_eq entries0752_eq entries0753_eq entries0754_eq entries0755_eq
      fourth0753
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0752_eq entries0753_eq entries0754_eq entries0755_eq entries0756_eq
      fourth0754
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0753_eq entries0754_eq entries0755_eq entries0756_eq entries0757_eq
      fourth0755
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0754_eq entries0755_eq entries0756_eq entries0757_eq entries0758_eq
      fourth0756
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0755_eq entries0756_eq entries0757_eq entries0758_eq entries0759_eq
      fourth0757
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0756_eq entries0757_eq entries0758_eq entries0759_eq entries0760_eq
      fourth0758
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0757_eq entries0758_eq entries0759_eq entries0760_eq entries0761_eq
      fourth0759

end NavierStokes.Nonuniqueness.Exact.November.Strain
