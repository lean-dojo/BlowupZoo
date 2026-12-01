/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries121
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries122
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries123
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth114

/-!
# The rows 976 to 983 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `976` to `983` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0976` to `fourth0983` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth122_spec` (one example): `fourthTest j` passes for the rows `976` to `983`.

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

/-- The tests of the fourth differences of the row `976` pass on the stored numbers of the
rows `974`, `975`, `976`, `977`, `978`. -/
theorem fourth0976 :
    fourthInner entries0974 entries0975 entries0976 entries0977 entries0978 = true := by
  cega

/-- The tests of the fourth differences of the row `977` pass on the stored numbers of the
rows `975`, `976`, `977`, `978`, `979`. -/
theorem fourth0977 :
    fourthInner entries0975 entries0976 entries0977 entries0978 entries0979 = true := by
  cega

/-- The tests of the fourth differences of the row `978` pass on the stored numbers of the
rows `976`, `977`, `978`, `979`, `980`. -/
theorem fourth0978 :
    fourthInner entries0976 entries0977 entries0978 entries0979 entries0980 = true := by
  cega

/-- The tests of the fourth differences of the row `979` pass on the stored numbers of the
rows `977`, `978`, `979`, `980`, `981`. -/
theorem fourth0979 :
    fourthInner entries0977 entries0978 entries0979 entries0980 entries0981 = true := by
  cega

/-- The tests of the fourth differences of the row `980` pass on the stored numbers of the
rows `978`, `979`, `980`, `981`, `982`. -/
theorem fourth0980 :
    fourthInner entries0978 entries0979 entries0980 entries0981 entries0982 = true := by
  cega

/-- The tests of the fourth differences of the row `981` pass on the stored numbers of the
rows `979`, `980`, `981`, `982`, `983`. -/
theorem fourth0981 :
    fourthInner entries0979 entries0980 entries0981 entries0982 entries0983 = true := by
  cega

/-- The tests of the fourth differences of the row `982` pass on the stored numbers of the
rows `980`, `981`, `982`, `983`, `984`. -/
theorem fourth0982 :
    fourthInner entries0980 entries0981 entries0982 entries0983 entries0984 = true := by
  cega

/-- The tests of the fourth differences of the row `983` pass on the stored numbers of the
rows `981`, `982`, `983`, `984`, `985`. -/
theorem fourth0983 :
    fourthInner entries0981 entries0982 entries0983 entries0984 entries0985 = true := by
  cega

/-- The test `fourthTest j` passes for `976 ≤ j ≤ 983`. -/
theorem fourth122_spec (j : ℕ) (ha : 976 ≤ j) (hb : j ≤ 983) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0974_eq entries0975_eq entries0976_eq entries0977_eq entries0978_eq
      fourth0976
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0975_eq entries0976_eq entries0977_eq entries0978_eq entries0979_eq
      fourth0977
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0976_eq entries0977_eq entries0978_eq entries0979_eq entries0980_eq
      fourth0978
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0977_eq entries0978_eq entries0979_eq entries0980_eq entries0981_eq
      fourth0979
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0978_eq entries0979_eq entries0980_eq entries0981_eq entries0982_eq
      fourth0980
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0979_eq entries0980_eq entries0981_eq entries0982_eq entries0983_eq
      fourth0981
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0980_eq entries0981_eq entries0982_eq entries0983_eq entries0984_eq
      fourth0982
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0981_eq entries0982_eq entries0983_eq entries0984_eq entries0985_eq
      fourth0983

end NavierStokes.Nonuniqueness.Exact.November.Strain
