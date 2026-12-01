/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries048
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries049
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries050
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth041

/-!
# The rows 392 to 399 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `392` to `399` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0392` to `fourth0399` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth049_spec` (one example): `fourthTest j` passes for the rows `392` to `399`.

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

/-- The tests of the fourth differences of the row `392` pass on the stored numbers of the
rows `390`, `391`, `392`, `393`, `394`. -/
theorem fourth0392 :
    fourthInner entries0390 entries0391 entries0392 entries0393 entries0394 = true := by
  cega

/-- The tests of the fourth differences of the row `393` pass on the stored numbers of the
rows `391`, `392`, `393`, `394`, `395`. -/
theorem fourth0393 :
    fourthInner entries0391 entries0392 entries0393 entries0394 entries0395 = true := by
  cega

/-- The tests of the fourth differences of the row `394` pass on the stored numbers of the
rows `392`, `393`, `394`, `395`, `396`. -/
theorem fourth0394 :
    fourthInner entries0392 entries0393 entries0394 entries0395 entries0396 = true := by
  cega

/-- The tests of the fourth differences of the row `395` pass on the stored numbers of the
rows `393`, `394`, `395`, `396`, `397`. -/
theorem fourth0395 :
    fourthInner entries0393 entries0394 entries0395 entries0396 entries0397 = true := by
  cega

/-- The tests of the fourth differences of the row `396` pass on the stored numbers of the
rows `394`, `395`, `396`, `397`, `398`. -/
theorem fourth0396 :
    fourthInner entries0394 entries0395 entries0396 entries0397 entries0398 = true := by
  cega

/-- The tests of the fourth differences of the row `397` pass on the stored numbers of the
rows `395`, `396`, `397`, `398`, `399`. -/
theorem fourth0397 :
    fourthInner entries0395 entries0396 entries0397 entries0398 entries0399 = true := by
  cega

/-- The tests of the fourth differences of the row `398` pass on the stored numbers of the
rows `396`, `397`, `398`, `399`, `400`. -/
theorem fourth0398 :
    fourthInner entries0396 entries0397 entries0398 entries0399 entries0400 = true := by
  cega

/-- The tests of the fourth differences of the row `399` pass on the stored numbers of the
rows `397`, `398`, `399`, `400`, `401`. -/
theorem fourth0399 :
    fourthInner entries0397 entries0398 entries0399 entries0400 entries0401 = true := by
  cega

/-- The test `fourthTest j` passes for `392 ≤ j ≤ 399`. -/
theorem fourth049_spec (j : ℕ) (ha : 392 ≤ j) (hb : j ≤ 399) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0390_eq entries0391_eq entries0392_eq entries0393_eq entries0394_eq
      fourth0392
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0391_eq entries0392_eq entries0393_eq entries0394_eq entries0395_eq
      fourth0393
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0392_eq entries0393_eq entries0394_eq entries0395_eq entries0396_eq
      fourth0394
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0393_eq entries0394_eq entries0395_eq entries0396_eq entries0397_eq
      fourth0395
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0394_eq entries0395_eq entries0396_eq entries0397_eq entries0398_eq
      fourth0396
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0395_eq entries0396_eq entries0397_eq entries0398_eq entries0399_eq
      fourth0397
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0396_eq entries0397_eq entries0398_eq entries0399_eq entries0400_eq
      fourth0398
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0397_eq entries0398_eq entries0399_eq entries0400_eq entries0401_eq
      fourth0399

end NavierStokes.Nonuniqueness.Exact.November.Strain
