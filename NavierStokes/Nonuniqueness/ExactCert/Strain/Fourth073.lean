/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries072
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries073
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries074
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth065

/-!
# The rows 584 to 591 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `584` to `591` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0584` to `fourth0591` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth073_spec` (one example): `fourthTest j` passes for the rows `584` to `591`.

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

/-- The tests of the fourth differences of the row `584` pass on the stored numbers of the
rows `582`, `583`, `584`, `585`, `586`. -/
theorem fourth0584 :
    fourthInner entries0582 entries0583 entries0584 entries0585 entries0586 = true := by
  cega

/-- The tests of the fourth differences of the row `585` pass on the stored numbers of the
rows `583`, `584`, `585`, `586`, `587`. -/
theorem fourth0585 :
    fourthInner entries0583 entries0584 entries0585 entries0586 entries0587 = true := by
  cega

/-- The tests of the fourth differences of the row `586` pass on the stored numbers of the
rows `584`, `585`, `586`, `587`, `588`. -/
theorem fourth0586 :
    fourthInner entries0584 entries0585 entries0586 entries0587 entries0588 = true := by
  cega

/-- The tests of the fourth differences of the row `587` pass on the stored numbers of the
rows `585`, `586`, `587`, `588`, `589`. -/
theorem fourth0587 :
    fourthInner entries0585 entries0586 entries0587 entries0588 entries0589 = true := by
  cega

/-- The tests of the fourth differences of the row `588` pass on the stored numbers of the
rows `586`, `587`, `588`, `589`, `590`. -/
theorem fourth0588 :
    fourthInner entries0586 entries0587 entries0588 entries0589 entries0590 = true := by
  cega

/-- The tests of the fourth differences of the row `589` pass on the stored numbers of the
rows `587`, `588`, `589`, `590`, `591`. -/
theorem fourth0589 :
    fourthInner entries0587 entries0588 entries0589 entries0590 entries0591 = true := by
  cega

/-- The tests of the fourth differences of the row `590` pass on the stored numbers of the
rows `588`, `589`, `590`, `591`, `592`. -/
theorem fourth0590 :
    fourthInner entries0588 entries0589 entries0590 entries0591 entries0592 = true := by
  cega

/-- The tests of the fourth differences of the row `591` pass on the stored numbers of the
rows `589`, `590`, `591`, `592`, `593`. -/
theorem fourth0591 :
    fourthInner entries0589 entries0590 entries0591 entries0592 entries0593 = true := by
  cega

/-- The test `fourthTest j` passes for `584 ≤ j ≤ 591`. -/
theorem fourth073_spec (j : ℕ) (ha : 584 ≤ j) (hb : j ≤ 591) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0582_eq entries0583_eq entries0584_eq entries0585_eq entries0586_eq
      fourth0584
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0583_eq entries0584_eq entries0585_eq entries0586_eq entries0587_eq
      fourth0585
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0584_eq entries0585_eq entries0586_eq entries0587_eq entries0588_eq
      fourth0586
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0585_eq entries0586_eq entries0587_eq entries0588_eq entries0589_eq
      fourth0587
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0586_eq entries0587_eq entries0588_eq entries0589_eq entries0590_eq
      fourth0588
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0587_eq entries0588_eq entries0589_eq entries0590_eq entries0591_eq
      fourth0589
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0588_eq entries0589_eq entries0590_eq entries0591_eq entries0592_eq
      fourth0590
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0589_eq entries0590_eq entries0591_eq entries0592_eq entries0593_eq
      fourth0591

end NavierStokes.Nonuniqueness.Exact.November.Strain
