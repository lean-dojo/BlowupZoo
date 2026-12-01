/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries060
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries061
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries062
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth053

/-!
# The rows 488 to 495 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `488` to `495` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0488` to `fourth0495` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth061_spec` (one example): `fourthTest j` passes for the rows `488` to `495`.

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

/-- The tests of the fourth differences of the row `488` pass on the stored numbers of the
rows `486`, `487`, `488`, `489`, `490`. -/
theorem fourth0488 :
    fourthInner entries0486 entries0487 entries0488 entries0489 entries0490 = true := by
  cega

/-- The tests of the fourth differences of the row `489` pass on the stored numbers of the
rows `487`, `488`, `489`, `490`, `491`. -/
theorem fourth0489 :
    fourthInner entries0487 entries0488 entries0489 entries0490 entries0491 = true := by
  cega

/-- The tests of the fourth differences of the row `490` pass on the stored numbers of the
rows `488`, `489`, `490`, `491`, `492`. -/
theorem fourth0490 :
    fourthInner entries0488 entries0489 entries0490 entries0491 entries0492 = true := by
  cega

/-- The tests of the fourth differences of the row `491` pass on the stored numbers of the
rows `489`, `490`, `491`, `492`, `493`. -/
theorem fourth0491 :
    fourthInner entries0489 entries0490 entries0491 entries0492 entries0493 = true := by
  cega

/-- The tests of the fourth differences of the row `492` pass on the stored numbers of the
rows `490`, `491`, `492`, `493`, `494`. -/
theorem fourth0492 :
    fourthInner entries0490 entries0491 entries0492 entries0493 entries0494 = true := by
  cega

/-- The tests of the fourth differences of the row `493` pass on the stored numbers of the
rows `491`, `492`, `493`, `494`, `495`. -/
theorem fourth0493 :
    fourthInner entries0491 entries0492 entries0493 entries0494 entries0495 = true := by
  cega

/-- The tests of the fourth differences of the row `494` pass on the stored numbers of the
rows `492`, `493`, `494`, `495`, `496`. -/
theorem fourth0494 :
    fourthInner entries0492 entries0493 entries0494 entries0495 entries0496 = true := by
  cega

/-- The tests of the fourth differences of the row `495` pass on the stored numbers of the
rows `493`, `494`, `495`, `496`, `497`. -/
theorem fourth0495 :
    fourthInner entries0493 entries0494 entries0495 entries0496 entries0497 = true := by
  cega

/-- The test `fourthTest j` passes for `488 ≤ j ≤ 495`. -/
theorem fourth061_spec (j : ℕ) (ha : 488 ≤ j) (hb : j ≤ 495) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0486_eq entries0487_eq entries0488_eq entries0489_eq entries0490_eq
      fourth0488
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0487_eq entries0488_eq entries0489_eq entries0490_eq entries0491_eq
      fourth0489
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0488_eq entries0489_eq entries0490_eq entries0491_eq entries0492_eq
      fourth0490
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0489_eq entries0490_eq entries0491_eq entries0492_eq entries0493_eq
      fourth0491
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0490_eq entries0491_eq entries0492_eq entries0493_eq entries0494_eq
      fourth0492
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0491_eq entries0492_eq entries0493_eq entries0494_eq entries0495_eq
      fourth0493
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0492_eq entries0493_eq entries0494_eq entries0495_eq entries0496_eq
      fourth0494
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0493_eq entries0494_eq entries0495_eq entries0496_eq entries0497_eq
      fourth0495

end NavierStokes.Nonuniqueness.Exact.November.Strain
