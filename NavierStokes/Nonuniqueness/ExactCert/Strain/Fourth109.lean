/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries108
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries109
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries110
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth101

/-!
# The rows 872 to 879 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `872` to `879` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0872` to `fourth0879` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth109_spec` (one example): `fourthTest j` passes for the rows `872` to `879`.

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

/-- The tests of the fourth differences of the row `872` pass on the stored numbers of the
rows `870`, `871`, `872`, `873`, `874`. -/
theorem fourth0872 :
    fourthInner entries0870 entries0871 entries0872 entries0873 entries0874 = true := by
  cega

/-- The tests of the fourth differences of the row `873` pass on the stored numbers of the
rows `871`, `872`, `873`, `874`, `875`. -/
theorem fourth0873 :
    fourthInner entries0871 entries0872 entries0873 entries0874 entries0875 = true := by
  cega

/-- The tests of the fourth differences of the row `874` pass on the stored numbers of the
rows `872`, `873`, `874`, `875`, `876`. -/
theorem fourth0874 :
    fourthInner entries0872 entries0873 entries0874 entries0875 entries0876 = true := by
  cega

/-- The tests of the fourth differences of the row `875` pass on the stored numbers of the
rows `873`, `874`, `875`, `876`, `877`. -/
theorem fourth0875 :
    fourthInner entries0873 entries0874 entries0875 entries0876 entries0877 = true := by
  cega

/-- The tests of the fourth differences of the row `876` pass on the stored numbers of the
rows `874`, `875`, `876`, `877`, `878`. -/
theorem fourth0876 :
    fourthInner entries0874 entries0875 entries0876 entries0877 entries0878 = true := by
  cega

/-- The tests of the fourth differences of the row `877` pass on the stored numbers of the
rows `875`, `876`, `877`, `878`, `879`. -/
theorem fourth0877 :
    fourthInner entries0875 entries0876 entries0877 entries0878 entries0879 = true := by
  cega

/-- The tests of the fourth differences of the row `878` pass on the stored numbers of the
rows `876`, `877`, `878`, `879`, `880`. -/
theorem fourth0878 :
    fourthInner entries0876 entries0877 entries0878 entries0879 entries0880 = true := by
  cega

/-- The tests of the fourth differences of the row `879` pass on the stored numbers of the
rows `877`, `878`, `879`, `880`, `881`. -/
theorem fourth0879 :
    fourthInner entries0877 entries0878 entries0879 entries0880 entries0881 = true := by
  cega

/-- The test `fourthTest j` passes for `872 ≤ j ≤ 879`. -/
theorem fourth109_spec (j : ℕ) (ha : 872 ≤ j) (hb : j ≤ 879) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0870_eq entries0871_eq entries0872_eq entries0873_eq entries0874_eq
      fourth0872
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0871_eq entries0872_eq entries0873_eq entries0874_eq entries0875_eq
      fourth0873
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0872_eq entries0873_eq entries0874_eq entries0875_eq entries0876_eq
      fourth0874
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0873_eq entries0874_eq entries0875_eq entries0876_eq entries0877_eq
      fourth0875
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0874_eq entries0875_eq entries0876_eq entries0877_eq entries0878_eq
      fourth0876
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0875_eq entries0876_eq entries0877_eq entries0878_eq entries0879_eq
      fourth0877
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0876_eq entries0877_eq entries0878_eq entries0879_eq entries0880_eq
      fourth0878
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0877_eq entries0878_eq entries0879_eq entries0880_eq entries0881_eq
      fourth0879

end NavierStokes.Nonuniqueness.Exact.November.Strain
