/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries132
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries133
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries134
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth125

/-!
# The rows 1064 to 1071 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1064` to `1071` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1064` to `fourth1071` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth133_spec` (one example): `fourthTest j` passes for the rows `1064` to `1071`.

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

/-- The tests of the fourth differences of the row `1064` pass on the stored numbers of the
rows `1062`, `1063`, `1064`, `1065`, `1066`. -/
theorem fourth1064 :
    fourthInner entries1062 entries1063 entries1064 entries1065 entries1066 = true := by
  cega

/-- The tests of the fourth differences of the row `1065` pass on the stored numbers of the
rows `1063`, `1064`, `1065`, `1066`, `1067`. -/
theorem fourth1065 :
    fourthInner entries1063 entries1064 entries1065 entries1066 entries1067 = true := by
  cega

/-- The tests of the fourth differences of the row `1066` pass on the stored numbers of the
rows `1064`, `1065`, `1066`, `1067`, `1068`. -/
theorem fourth1066 :
    fourthInner entries1064 entries1065 entries1066 entries1067 entries1068 = true := by
  cega

/-- The tests of the fourth differences of the row `1067` pass on the stored numbers of the
rows `1065`, `1066`, `1067`, `1068`, `1069`. -/
theorem fourth1067 :
    fourthInner entries1065 entries1066 entries1067 entries1068 entries1069 = true := by
  cega

/-- The tests of the fourth differences of the row `1068` pass on the stored numbers of the
rows `1066`, `1067`, `1068`, `1069`, `1070`. -/
theorem fourth1068 :
    fourthInner entries1066 entries1067 entries1068 entries1069 entries1070 = true := by
  cega

/-- The tests of the fourth differences of the row `1069` pass on the stored numbers of the
rows `1067`, `1068`, `1069`, `1070`, `1071`. -/
theorem fourth1069 :
    fourthInner entries1067 entries1068 entries1069 entries1070 entries1071 = true := by
  cega

/-- The tests of the fourth differences of the row `1070` pass on the stored numbers of the
rows `1068`, `1069`, `1070`, `1071`, `1072`. -/
theorem fourth1070 :
    fourthInner entries1068 entries1069 entries1070 entries1071 entries1072 = true := by
  cega

/-- The tests of the fourth differences of the row `1071` pass on the stored numbers of the
rows `1069`, `1070`, `1071`, `1072`, `1073`. -/
theorem fourth1071 :
    fourthInner entries1069 entries1070 entries1071 entries1072 entries1073 = true := by
  cega

/-- The test `fourthTest j` passes for `1064 ≤ j ≤ 1071`. -/
theorem fourth133_spec (j : ℕ) (ha : 1064 ≤ j) (hb : j ≤ 1071) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1062_eq entries1063_eq entries1064_eq entries1065_eq entries1066_eq
      fourth1064
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1063_eq entries1064_eq entries1065_eq entries1066_eq entries1067_eq
      fourth1065
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1064_eq entries1065_eq entries1066_eq entries1067_eq entries1068_eq
      fourth1066
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1065_eq entries1066_eq entries1067_eq entries1068_eq entries1069_eq
      fourth1067
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1066_eq entries1067_eq entries1068_eq entries1069_eq entries1070_eq
      fourth1068
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1067_eq entries1068_eq entries1069_eq entries1070_eq entries1071_eq
      fourth1069
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1068_eq entries1069_eq entries1070_eq entries1071_eq entries1072_eq
      fourth1070
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1069_eq entries1070_eq entries1071_eq entries1072_eq entries1073_eq
      fourth1071

end NavierStokes.Nonuniqueness.Exact.November.Strain
