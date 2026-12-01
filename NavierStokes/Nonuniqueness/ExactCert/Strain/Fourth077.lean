/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries076
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries077
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries078
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth069

/-!
# The rows 616 to 623 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `616` to `623` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0616` to `fourth0623` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth077_spec` (one example): `fourthTest j` passes for the rows `616` to `623`.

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

/-- The tests of the fourth differences of the row `616` pass on the stored numbers of the
rows `614`, `615`, `616`, `617`, `618`. -/
theorem fourth0616 :
    fourthInner entries0614 entries0615 entries0616 entries0617 entries0618 = true := by
  cega

/-- The tests of the fourth differences of the row `617` pass on the stored numbers of the
rows `615`, `616`, `617`, `618`, `619`. -/
theorem fourth0617 :
    fourthInner entries0615 entries0616 entries0617 entries0618 entries0619 = true := by
  cega

/-- The tests of the fourth differences of the row `618` pass on the stored numbers of the
rows `616`, `617`, `618`, `619`, `620`. -/
theorem fourth0618 :
    fourthInner entries0616 entries0617 entries0618 entries0619 entries0620 = true := by
  cega

/-- The tests of the fourth differences of the row `619` pass on the stored numbers of the
rows `617`, `618`, `619`, `620`, `621`. -/
theorem fourth0619 :
    fourthInner entries0617 entries0618 entries0619 entries0620 entries0621 = true := by
  cega

/-- The tests of the fourth differences of the row `620` pass on the stored numbers of the
rows `618`, `619`, `620`, `621`, `622`. -/
theorem fourth0620 :
    fourthInner entries0618 entries0619 entries0620 entries0621 entries0622 = true := by
  cega

/-- The tests of the fourth differences of the row `621` pass on the stored numbers of the
rows `619`, `620`, `621`, `622`, `623`. -/
theorem fourth0621 :
    fourthInner entries0619 entries0620 entries0621 entries0622 entries0623 = true := by
  cega

/-- The tests of the fourth differences of the row `622` pass on the stored numbers of the
rows `620`, `621`, `622`, `623`, `624`. -/
theorem fourth0622 :
    fourthInner entries0620 entries0621 entries0622 entries0623 entries0624 = true := by
  cega

/-- The tests of the fourth differences of the row `623` pass on the stored numbers of the
rows `621`, `622`, `623`, `624`, `625`. -/
theorem fourth0623 :
    fourthInner entries0621 entries0622 entries0623 entries0624 entries0625 = true := by
  cega

/-- The test `fourthTest j` passes for `616 ≤ j ≤ 623`. -/
theorem fourth077_spec (j : ℕ) (ha : 616 ≤ j) (hb : j ≤ 623) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0614_eq entries0615_eq entries0616_eq entries0617_eq entries0618_eq
      fourth0616
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0615_eq entries0616_eq entries0617_eq entries0618_eq entries0619_eq
      fourth0617
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0616_eq entries0617_eq entries0618_eq entries0619_eq entries0620_eq
      fourth0618
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0617_eq entries0618_eq entries0619_eq entries0620_eq entries0621_eq
      fourth0619
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0618_eq entries0619_eq entries0620_eq entries0621_eq entries0622_eq
      fourth0620
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0619_eq entries0620_eq entries0621_eq entries0622_eq entries0623_eq
      fourth0621
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0620_eq entries0621_eq entries0622_eq entries0623_eq entries0624_eq
      fourth0622
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0621_eq entries0622_eq entries0623_eq entries0624_eq entries0625_eq
      fourth0623

end NavierStokes.Nonuniqueness.Exact.November.Strain
