/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries077
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries078
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries079
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth070

/-!
# The rows 624 to 631 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `624` to `631` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0624` to `fourth0631` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth078_spec` (one example): `fourthTest j` passes for the rows `624` to `631`.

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

/-- The tests of the fourth differences of the row `624` pass on the stored numbers of the
rows `622`, `623`, `624`, `625`, `626`. -/
theorem fourth0624 :
    fourthInner entries0622 entries0623 entries0624 entries0625 entries0626 = true := by
  cega

/-- The tests of the fourth differences of the row `625` pass on the stored numbers of the
rows `623`, `624`, `625`, `626`, `627`. -/
theorem fourth0625 :
    fourthInner entries0623 entries0624 entries0625 entries0626 entries0627 = true := by
  cega

/-- The tests of the fourth differences of the row `626` pass on the stored numbers of the
rows `624`, `625`, `626`, `627`, `628`. -/
theorem fourth0626 :
    fourthInner entries0624 entries0625 entries0626 entries0627 entries0628 = true := by
  cega

/-- The tests of the fourth differences of the row `627` pass on the stored numbers of the
rows `625`, `626`, `627`, `628`, `629`. -/
theorem fourth0627 :
    fourthInner entries0625 entries0626 entries0627 entries0628 entries0629 = true := by
  cega

/-- The tests of the fourth differences of the row `628` pass on the stored numbers of the
rows `626`, `627`, `628`, `629`, `630`. -/
theorem fourth0628 :
    fourthInner entries0626 entries0627 entries0628 entries0629 entries0630 = true := by
  cega

/-- The tests of the fourth differences of the row `629` pass on the stored numbers of the
rows `627`, `628`, `629`, `630`, `631`. -/
theorem fourth0629 :
    fourthInner entries0627 entries0628 entries0629 entries0630 entries0631 = true := by
  cega

/-- The tests of the fourth differences of the row `630` pass on the stored numbers of the
rows `628`, `629`, `630`, `631`, `632`. -/
theorem fourth0630 :
    fourthInner entries0628 entries0629 entries0630 entries0631 entries0632 = true := by
  cega

/-- The tests of the fourth differences of the row `631` pass on the stored numbers of the
rows `629`, `630`, `631`, `632`, `633`. -/
theorem fourth0631 :
    fourthInner entries0629 entries0630 entries0631 entries0632 entries0633 = true := by
  cega

/-- The test `fourthTest j` passes for `624 ≤ j ≤ 631`. -/
theorem fourth078_spec (j : ℕ) (ha : 624 ≤ j) (hb : j ≤ 631) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0622_eq entries0623_eq entries0624_eq entries0625_eq entries0626_eq
      fourth0624
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0623_eq entries0624_eq entries0625_eq entries0626_eq entries0627_eq
      fourth0625
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0624_eq entries0625_eq entries0626_eq entries0627_eq entries0628_eq
      fourth0626
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0625_eq entries0626_eq entries0627_eq entries0628_eq entries0629_eq
      fourth0627
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0626_eq entries0627_eq entries0628_eq entries0629_eq entries0630_eq
      fourth0628
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0627_eq entries0628_eq entries0629_eq entries0630_eq entries0631_eq
      fourth0629
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0628_eq entries0629_eq entries0630_eq entries0631_eq entries0632_eq
      fourth0630
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0629_eq entries0630_eq entries0631_eq entries0632_eq entries0633_eq
      fourth0631

end NavierStokes.Nonuniqueness.Exact.November.Strain
