/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries059
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries060
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries061
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth052

/-!
# The rows 480 to 487 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `480` to `487` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0480` to `fourth0487` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth060_spec` (one example): `fourthTest j` passes for the rows `480` to `487`.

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

/-- The tests of the fourth differences of the row `480` pass on the stored numbers of the
rows `478`, `479`, `480`, `481`, `482`. -/
theorem fourth0480 :
    fourthInner entries0478 entries0479 entries0480 entries0481 entries0482 = true := by
  cega

/-- The tests of the fourth differences of the row `481` pass on the stored numbers of the
rows `479`, `480`, `481`, `482`, `483`. -/
theorem fourth0481 :
    fourthInner entries0479 entries0480 entries0481 entries0482 entries0483 = true := by
  cega

/-- The tests of the fourth differences of the row `482` pass on the stored numbers of the
rows `480`, `481`, `482`, `483`, `484`. -/
theorem fourth0482 :
    fourthInner entries0480 entries0481 entries0482 entries0483 entries0484 = true := by
  cega

/-- The tests of the fourth differences of the row `483` pass on the stored numbers of the
rows `481`, `482`, `483`, `484`, `485`. -/
theorem fourth0483 :
    fourthInner entries0481 entries0482 entries0483 entries0484 entries0485 = true := by
  cega

/-- The tests of the fourth differences of the row `484` pass on the stored numbers of the
rows `482`, `483`, `484`, `485`, `486`. -/
theorem fourth0484 :
    fourthInner entries0482 entries0483 entries0484 entries0485 entries0486 = true := by
  cega

/-- The tests of the fourth differences of the row `485` pass on the stored numbers of the
rows `483`, `484`, `485`, `486`, `487`. -/
theorem fourth0485 :
    fourthInner entries0483 entries0484 entries0485 entries0486 entries0487 = true := by
  cega

/-- The tests of the fourth differences of the row `486` pass on the stored numbers of the
rows `484`, `485`, `486`, `487`, `488`. -/
theorem fourth0486 :
    fourthInner entries0484 entries0485 entries0486 entries0487 entries0488 = true := by
  cega

/-- The tests of the fourth differences of the row `487` pass on the stored numbers of the
rows `485`, `486`, `487`, `488`, `489`. -/
theorem fourth0487 :
    fourthInner entries0485 entries0486 entries0487 entries0488 entries0489 = true := by
  cega

/-- The test `fourthTest j` passes for `480 ≤ j ≤ 487`. -/
theorem fourth060_spec (j : ℕ) (ha : 480 ≤ j) (hb : j ≤ 487) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0478_eq entries0479_eq entries0480_eq entries0481_eq entries0482_eq
      fourth0480
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0479_eq entries0480_eq entries0481_eq entries0482_eq entries0483_eq
      fourth0481
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0480_eq entries0481_eq entries0482_eq entries0483_eq entries0484_eq
      fourth0482
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0481_eq entries0482_eq entries0483_eq entries0484_eq entries0485_eq
      fourth0483
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0482_eq entries0483_eq entries0484_eq entries0485_eq entries0486_eq
      fourth0484
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0483_eq entries0484_eq entries0485_eq entries0486_eq entries0487_eq
      fourth0485
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0484_eq entries0485_eq entries0486_eq entries0487_eq entries0488_eq
      fourth0486
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0485_eq entries0486_eq entries0487_eq entries0488_eq entries0489_eq
      fourth0487

end NavierStokes.Nonuniqueness.Exact.November.Strain
