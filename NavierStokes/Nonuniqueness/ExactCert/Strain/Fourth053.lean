/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries052
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries053
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries054
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth045

/-!
# The rows 424 to 431 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `424` to `431` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0424` to `fourth0431` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth053_spec` (one example): `fourthTest j` passes for the rows `424` to `431`.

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

/-- The tests of the fourth differences of the row `424` pass on the stored numbers of the
rows `422`, `423`, `424`, `425`, `426`. -/
theorem fourth0424 :
    fourthInner entries0422 entries0423 entries0424 entries0425 entries0426 = true := by
  cega

/-- The tests of the fourth differences of the row `425` pass on the stored numbers of the
rows `423`, `424`, `425`, `426`, `427`. -/
theorem fourth0425 :
    fourthInner entries0423 entries0424 entries0425 entries0426 entries0427 = true := by
  cega

/-- The tests of the fourth differences of the row `426` pass on the stored numbers of the
rows `424`, `425`, `426`, `427`, `428`. -/
theorem fourth0426 :
    fourthInner entries0424 entries0425 entries0426 entries0427 entries0428 = true := by
  cega

/-- The tests of the fourth differences of the row `427` pass on the stored numbers of the
rows `425`, `426`, `427`, `428`, `429`. -/
theorem fourth0427 :
    fourthInner entries0425 entries0426 entries0427 entries0428 entries0429 = true := by
  cega

/-- The tests of the fourth differences of the row `428` pass on the stored numbers of the
rows `426`, `427`, `428`, `429`, `430`. -/
theorem fourth0428 :
    fourthInner entries0426 entries0427 entries0428 entries0429 entries0430 = true := by
  cega

/-- The tests of the fourth differences of the row `429` pass on the stored numbers of the
rows `427`, `428`, `429`, `430`, `431`. -/
theorem fourth0429 :
    fourthInner entries0427 entries0428 entries0429 entries0430 entries0431 = true := by
  cega

/-- The tests of the fourth differences of the row `430` pass on the stored numbers of the
rows `428`, `429`, `430`, `431`, `432`. -/
theorem fourth0430 :
    fourthInner entries0428 entries0429 entries0430 entries0431 entries0432 = true := by
  cega

/-- The tests of the fourth differences of the row `431` pass on the stored numbers of the
rows `429`, `430`, `431`, `432`, `433`. -/
theorem fourth0431 :
    fourthInner entries0429 entries0430 entries0431 entries0432 entries0433 = true := by
  cega

/-- The test `fourthTest j` passes for `424 ≤ j ≤ 431`. -/
theorem fourth053_spec (j : ℕ) (ha : 424 ≤ j) (hb : j ≤ 431) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0422_eq entries0423_eq entries0424_eq entries0425_eq entries0426_eq
      fourth0424
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0423_eq entries0424_eq entries0425_eq entries0426_eq entries0427_eq
      fourth0425
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0424_eq entries0425_eq entries0426_eq entries0427_eq entries0428_eq
      fourth0426
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0425_eq entries0426_eq entries0427_eq entries0428_eq entries0429_eq
      fourth0427
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0426_eq entries0427_eq entries0428_eq entries0429_eq entries0430_eq
      fourth0428
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0427_eq entries0428_eq entries0429_eq entries0430_eq entries0431_eq
      fourth0429
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0428_eq entries0429_eq entries0430_eq entries0431_eq entries0432_eq
      fourth0430
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0429_eq entries0430_eq entries0431_eq entries0432_eq entries0433_eq
      fourth0431

end NavierStokes.Nonuniqueness.Exact.November.Strain
