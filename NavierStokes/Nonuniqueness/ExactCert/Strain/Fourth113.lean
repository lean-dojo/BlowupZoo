/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries112
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries113
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries114
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth105

/-!
# The rows 904 to 911 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `904` to `911` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0904` to `fourth0911` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth113_spec` (one example): `fourthTest j` passes for the rows `904` to `911`.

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

/-- The tests of the fourth differences of the row `904` pass on the stored numbers of the
rows `902`, `903`, `904`, `905`, `906`. -/
theorem fourth0904 :
    fourthInner entries0902 entries0903 entries0904 entries0905 entries0906 = true := by
  cega

/-- The tests of the fourth differences of the row `905` pass on the stored numbers of the
rows `903`, `904`, `905`, `906`, `907`. -/
theorem fourth0905 :
    fourthInner entries0903 entries0904 entries0905 entries0906 entries0907 = true := by
  cega

/-- The tests of the fourth differences of the row `906` pass on the stored numbers of the
rows `904`, `905`, `906`, `907`, `908`. -/
theorem fourth0906 :
    fourthInner entries0904 entries0905 entries0906 entries0907 entries0908 = true := by
  cega

/-- The tests of the fourth differences of the row `907` pass on the stored numbers of the
rows `905`, `906`, `907`, `908`, `909`. -/
theorem fourth0907 :
    fourthInner entries0905 entries0906 entries0907 entries0908 entries0909 = true := by
  cega

/-- The tests of the fourth differences of the row `908` pass on the stored numbers of the
rows `906`, `907`, `908`, `909`, `910`. -/
theorem fourth0908 :
    fourthInner entries0906 entries0907 entries0908 entries0909 entries0910 = true := by
  cega

/-- The tests of the fourth differences of the row `909` pass on the stored numbers of the
rows `907`, `908`, `909`, `910`, `911`. -/
theorem fourth0909 :
    fourthInner entries0907 entries0908 entries0909 entries0910 entries0911 = true := by
  cega

/-- The tests of the fourth differences of the row `910` pass on the stored numbers of the
rows `908`, `909`, `910`, `911`, `912`. -/
theorem fourth0910 :
    fourthInner entries0908 entries0909 entries0910 entries0911 entries0912 = true := by
  cega

/-- The tests of the fourth differences of the row `911` pass on the stored numbers of the
rows `909`, `910`, `911`, `912`, `913`. -/
theorem fourth0911 :
    fourthInner entries0909 entries0910 entries0911 entries0912 entries0913 = true := by
  cega

/-- The test `fourthTest j` passes for `904 ≤ j ≤ 911`. -/
theorem fourth113_spec (j : ℕ) (ha : 904 ≤ j) (hb : j ≤ 911) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0902_eq entries0903_eq entries0904_eq entries0905_eq entries0906_eq
      fourth0904
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0903_eq entries0904_eq entries0905_eq entries0906_eq entries0907_eq
      fourth0905
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0904_eq entries0905_eq entries0906_eq entries0907_eq entries0908_eq
      fourth0906
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0905_eq entries0906_eq entries0907_eq entries0908_eq entries0909_eq
      fourth0907
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0906_eq entries0907_eq entries0908_eq entries0909_eq entries0910_eq
      fourth0908
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0907_eq entries0908_eq entries0909_eq entries0910_eq entries0911_eq
      fourth0909
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0908_eq entries0909_eq entries0910_eq entries0911_eq entries0912_eq
      fourth0910
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0909_eq entries0910_eq entries0911_eq entries0912_eq entries0913_eq
      fourth0911

end NavierStokes.Nonuniqueness.Exact.November.Strain
