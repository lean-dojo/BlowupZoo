/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries064
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries065
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries066
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth057

/-!
# The rows 520 to 527 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `520` to `527` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0520` to `fourth0527` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth065_spec` (one example): `fourthTest j` passes for the rows `520` to `527`.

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

/-- The tests of the fourth differences of the row `520` pass on the stored numbers of the
rows `518`, `519`, `520`, `521`, `522`. -/
theorem fourth0520 :
    fourthInner entries0518 entries0519 entries0520 entries0521 entries0522 = true := by
  cega

/-- The tests of the fourth differences of the row `521` pass on the stored numbers of the
rows `519`, `520`, `521`, `522`, `523`. -/
theorem fourth0521 :
    fourthInner entries0519 entries0520 entries0521 entries0522 entries0523 = true := by
  cega

/-- The tests of the fourth differences of the row `522` pass on the stored numbers of the
rows `520`, `521`, `522`, `523`, `524`. -/
theorem fourth0522 :
    fourthInner entries0520 entries0521 entries0522 entries0523 entries0524 = true := by
  cega

/-- The tests of the fourth differences of the row `523` pass on the stored numbers of the
rows `521`, `522`, `523`, `524`, `525`. -/
theorem fourth0523 :
    fourthInner entries0521 entries0522 entries0523 entries0524 entries0525 = true := by
  cega

/-- The tests of the fourth differences of the row `524` pass on the stored numbers of the
rows `522`, `523`, `524`, `525`, `526`. -/
theorem fourth0524 :
    fourthInner entries0522 entries0523 entries0524 entries0525 entries0526 = true := by
  cega

/-- The tests of the fourth differences of the row `525` pass on the stored numbers of the
rows `523`, `524`, `525`, `526`, `527`. -/
theorem fourth0525 :
    fourthInner entries0523 entries0524 entries0525 entries0526 entries0527 = true := by
  cega

/-- The tests of the fourth differences of the row `526` pass on the stored numbers of the
rows `524`, `525`, `526`, `527`, `528`. -/
theorem fourth0526 :
    fourthInner entries0524 entries0525 entries0526 entries0527 entries0528 = true := by
  cega

/-- The tests of the fourth differences of the row `527` pass on the stored numbers of the
rows `525`, `526`, `527`, `528`, `529`. -/
theorem fourth0527 :
    fourthInner entries0525 entries0526 entries0527 entries0528 entries0529 = true := by
  cega

/-- The test `fourthTest j` passes for `520 ≤ j ≤ 527`. -/
theorem fourth065_spec (j : ℕ) (ha : 520 ≤ j) (hb : j ≤ 527) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0518_eq entries0519_eq entries0520_eq entries0521_eq entries0522_eq
      fourth0520
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0519_eq entries0520_eq entries0521_eq entries0522_eq entries0523_eq
      fourth0521
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0520_eq entries0521_eq entries0522_eq entries0523_eq entries0524_eq
      fourth0522
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0521_eq entries0522_eq entries0523_eq entries0524_eq entries0525_eq
      fourth0523
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0522_eq entries0523_eq entries0524_eq entries0525_eq entries0526_eq
      fourth0524
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0523_eq entries0524_eq entries0525_eq entries0526_eq entries0527_eq
      fourth0525
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0524_eq entries0525_eq entries0526_eq entries0527_eq entries0528_eq
      fourth0526
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0525_eq entries0526_eq entries0527_eq entries0528_eq entries0529_eq
      fourth0527

end NavierStokes.Nonuniqueness.Exact.November.Strain
