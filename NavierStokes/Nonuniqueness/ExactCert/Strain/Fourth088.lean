/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries087
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries088
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries089
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth080

/-!
# The rows 704 to 711 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `704` to `711` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0704` to `fourth0711` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth088_spec` (one example): `fourthTest j` passes for the rows `704` to `711`.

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

/-- The tests of the fourth differences of the row `704` pass on the stored numbers of the
rows `702`, `703`, `704`, `705`, `706`. -/
theorem fourth0704 :
    fourthInner entries0702 entries0703 entries0704 entries0705 entries0706 = true := by
  cega

/-- The tests of the fourth differences of the row `705` pass on the stored numbers of the
rows `703`, `704`, `705`, `706`, `707`. -/
theorem fourth0705 :
    fourthInner entries0703 entries0704 entries0705 entries0706 entries0707 = true := by
  cega

/-- The tests of the fourth differences of the row `706` pass on the stored numbers of the
rows `704`, `705`, `706`, `707`, `708`. -/
theorem fourth0706 :
    fourthInner entries0704 entries0705 entries0706 entries0707 entries0708 = true := by
  cega

/-- The tests of the fourth differences of the row `707` pass on the stored numbers of the
rows `705`, `706`, `707`, `708`, `709`. -/
theorem fourth0707 :
    fourthInner entries0705 entries0706 entries0707 entries0708 entries0709 = true := by
  cega

/-- The tests of the fourth differences of the row `708` pass on the stored numbers of the
rows `706`, `707`, `708`, `709`, `710`. -/
theorem fourth0708 :
    fourthInner entries0706 entries0707 entries0708 entries0709 entries0710 = true := by
  cega

/-- The tests of the fourth differences of the row `709` pass on the stored numbers of the
rows `707`, `708`, `709`, `710`, `711`. -/
theorem fourth0709 :
    fourthInner entries0707 entries0708 entries0709 entries0710 entries0711 = true := by
  cega

/-- The tests of the fourth differences of the row `710` pass on the stored numbers of the
rows `708`, `709`, `710`, `711`, `712`. -/
theorem fourth0710 :
    fourthInner entries0708 entries0709 entries0710 entries0711 entries0712 = true := by
  cega

/-- The tests of the fourth differences of the row `711` pass on the stored numbers of the
rows `709`, `710`, `711`, `712`, `713`. -/
theorem fourth0711 :
    fourthInner entries0709 entries0710 entries0711 entries0712 entries0713 = true := by
  cega

/-- The test `fourthTest j` passes for `704 ≤ j ≤ 711`. -/
theorem fourth088_spec (j : ℕ) (ha : 704 ≤ j) (hb : j ≤ 711) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0702_eq entries0703_eq entries0704_eq entries0705_eq entries0706_eq
      fourth0704
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0703_eq entries0704_eq entries0705_eq entries0706_eq entries0707_eq
      fourth0705
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0704_eq entries0705_eq entries0706_eq entries0707_eq entries0708_eq
      fourth0706
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0705_eq entries0706_eq entries0707_eq entries0708_eq entries0709_eq
      fourth0707
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0706_eq entries0707_eq entries0708_eq entries0709_eq entries0710_eq
      fourth0708
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0707_eq entries0708_eq entries0709_eq entries0710_eq entries0711_eq
      fourth0709
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0708_eq entries0709_eq entries0710_eq entries0711_eq entries0712_eq
      fourth0710
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0709_eq entries0710_eq entries0711_eq entries0712_eq entries0713_eq
      fourth0711

end NavierStokes.Nonuniqueness.Exact.November.Strain
