/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries120
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries121
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries122
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth113

/-!
# The rows 968 to 975 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `968` to `975` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0968` to `fourth0975` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth121_spec` (one example): `fourthTest j` passes for the rows `968` to `975`.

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

/-- The tests of the fourth differences of the row `968` pass on the stored numbers of the
rows `966`, `967`, `968`, `969`, `970`. -/
theorem fourth0968 :
    fourthInner entries0966 entries0967 entries0968 entries0969 entries0970 = true := by
  cega

/-- The tests of the fourth differences of the row `969` pass on the stored numbers of the
rows `967`, `968`, `969`, `970`, `971`. -/
theorem fourth0969 :
    fourthInner entries0967 entries0968 entries0969 entries0970 entries0971 = true := by
  cega

/-- The tests of the fourth differences of the row `970` pass on the stored numbers of the
rows `968`, `969`, `970`, `971`, `972`. -/
theorem fourth0970 :
    fourthInner entries0968 entries0969 entries0970 entries0971 entries0972 = true := by
  cega

/-- The tests of the fourth differences of the row `971` pass on the stored numbers of the
rows `969`, `970`, `971`, `972`, `973`. -/
theorem fourth0971 :
    fourthInner entries0969 entries0970 entries0971 entries0972 entries0973 = true := by
  cega

/-- The tests of the fourth differences of the row `972` pass on the stored numbers of the
rows `970`, `971`, `972`, `973`, `974`. -/
theorem fourth0972 :
    fourthInner entries0970 entries0971 entries0972 entries0973 entries0974 = true := by
  cega

/-- The tests of the fourth differences of the row `973` pass on the stored numbers of the
rows `971`, `972`, `973`, `974`, `975`. -/
theorem fourth0973 :
    fourthInner entries0971 entries0972 entries0973 entries0974 entries0975 = true := by
  cega

/-- The tests of the fourth differences of the row `974` pass on the stored numbers of the
rows `972`, `973`, `974`, `975`, `976`. -/
theorem fourth0974 :
    fourthInner entries0972 entries0973 entries0974 entries0975 entries0976 = true := by
  cega

/-- The tests of the fourth differences of the row `975` pass on the stored numbers of the
rows `973`, `974`, `975`, `976`, `977`. -/
theorem fourth0975 :
    fourthInner entries0973 entries0974 entries0975 entries0976 entries0977 = true := by
  cega

/-- The test `fourthTest j` passes for `968 ≤ j ≤ 975`. -/
theorem fourth121_spec (j : ℕ) (ha : 968 ≤ j) (hb : j ≤ 975) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0966_eq entries0967_eq entries0968_eq entries0969_eq entries0970_eq
      fourth0968
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0967_eq entries0968_eq entries0969_eq entries0970_eq entries0971_eq
      fourth0969
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0968_eq entries0969_eq entries0970_eq entries0971_eq entries0972_eq
      fourth0970
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0969_eq entries0970_eq entries0971_eq entries0972_eq entries0973_eq
      fourth0971
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0970_eq entries0971_eq entries0972_eq entries0973_eq entries0974_eq
      fourth0972
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0971_eq entries0972_eq entries0973_eq entries0974_eq entries0975_eq
      fourth0973
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0972_eq entries0973_eq entries0974_eq entries0975_eq entries0976_eq
      fourth0974
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0973_eq entries0974_eq entries0975_eq entries0976_eq entries0977_eq
      fourth0975

end NavierStokes.Nonuniqueness.Exact.November.Strain
