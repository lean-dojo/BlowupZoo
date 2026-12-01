/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries088
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries089
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries090
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth081

/-!
# The rows 712 to 719 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `712` to `719` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0712` to `fourth0719` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth089_spec` (one example): `fourthTest j` passes for the rows `712` to `719`.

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

/-- The tests of the fourth differences of the row `712` pass on the stored numbers of the
rows `710`, `711`, `712`, `713`, `714`. -/
theorem fourth0712 :
    fourthInner entries0710 entries0711 entries0712 entries0713 entries0714 = true := by
  cega

/-- The tests of the fourth differences of the row `713` pass on the stored numbers of the
rows `711`, `712`, `713`, `714`, `715`. -/
theorem fourth0713 :
    fourthInner entries0711 entries0712 entries0713 entries0714 entries0715 = true := by
  cega

/-- The tests of the fourth differences of the row `714` pass on the stored numbers of the
rows `712`, `713`, `714`, `715`, `716`. -/
theorem fourth0714 :
    fourthInner entries0712 entries0713 entries0714 entries0715 entries0716 = true := by
  cega

/-- The tests of the fourth differences of the row `715` pass on the stored numbers of the
rows `713`, `714`, `715`, `716`, `717`. -/
theorem fourth0715 :
    fourthInner entries0713 entries0714 entries0715 entries0716 entries0717 = true := by
  cega

/-- The tests of the fourth differences of the row `716` pass on the stored numbers of the
rows `714`, `715`, `716`, `717`, `718`. -/
theorem fourth0716 :
    fourthInner entries0714 entries0715 entries0716 entries0717 entries0718 = true := by
  cega

/-- The tests of the fourth differences of the row `717` pass on the stored numbers of the
rows `715`, `716`, `717`, `718`, `719`. -/
theorem fourth0717 :
    fourthInner entries0715 entries0716 entries0717 entries0718 entries0719 = true := by
  cega

/-- The tests of the fourth differences of the row `718` pass on the stored numbers of the
rows `716`, `717`, `718`, `719`, `720`. -/
theorem fourth0718 :
    fourthInner entries0716 entries0717 entries0718 entries0719 entries0720 = true := by
  cega

/-- The tests of the fourth differences of the row `719` pass on the stored numbers of the
rows `717`, `718`, `719`, `720`, `721`. -/
theorem fourth0719 :
    fourthInner entries0717 entries0718 entries0719 entries0720 entries0721 = true := by
  cega

/-- The test `fourthTest j` passes for `712 ≤ j ≤ 719`. -/
theorem fourth089_spec (j : ℕ) (ha : 712 ≤ j) (hb : j ≤ 719) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0710_eq entries0711_eq entries0712_eq entries0713_eq entries0714_eq
      fourth0712
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0711_eq entries0712_eq entries0713_eq entries0714_eq entries0715_eq
      fourth0713
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0712_eq entries0713_eq entries0714_eq entries0715_eq entries0716_eq
      fourth0714
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0713_eq entries0714_eq entries0715_eq entries0716_eq entries0717_eq
      fourth0715
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0714_eq entries0715_eq entries0716_eq entries0717_eq entries0718_eq
      fourth0716
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0715_eq entries0716_eq entries0717_eq entries0718_eq entries0719_eq
      fourth0717
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0716_eq entries0717_eq entries0718_eq entries0719_eq entries0720_eq
      fourth0718
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0717_eq entries0718_eq entries0719_eq entries0720_eq entries0721_eq
      fourth0719

end NavierStokes.Nonuniqueness.Exact.November.Strain
