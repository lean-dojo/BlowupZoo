/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries128
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries129
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries130
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth121

/-!
# The rows 1032 to 1039 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1032` to `1039` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1032` to `fourth1039` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth129_spec` (one example): `fourthTest j` passes for the rows `1032` to `1039`.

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

/-- The tests of the fourth differences of the row `1032` pass on the stored numbers of the
rows `1030`, `1031`, `1032`, `1033`, `1034`. -/
theorem fourth1032 :
    fourthInner entries1030 entries1031 entries1032 entries1033 entries1034 = true := by
  cega

/-- The tests of the fourth differences of the row `1033` pass on the stored numbers of the
rows `1031`, `1032`, `1033`, `1034`, `1035`. -/
theorem fourth1033 :
    fourthInner entries1031 entries1032 entries1033 entries1034 entries1035 = true := by
  cega

/-- The tests of the fourth differences of the row `1034` pass on the stored numbers of the
rows `1032`, `1033`, `1034`, `1035`, `1036`. -/
theorem fourth1034 :
    fourthInner entries1032 entries1033 entries1034 entries1035 entries1036 = true := by
  cega

/-- The tests of the fourth differences of the row `1035` pass on the stored numbers of the
rows `1033`, `1034`, `1035`, `1036`, `1037`. -/
theorem fourth1035 :
    fourthInner entries1033 entries1034 entries1035 entries1036 entries1037 = true := by
  cega

/-- The tests of the fourth differences of the row `1036` pass on the stored numbers of the
rows `1034`, `1035`, `1036`, `1037`, `1038`. -/
theorem fourth1036 :
    fourthInner entries1034 entries1035 entries1036 entries1037 entries1038 = true := by
  cega

/-- The tests of the fourth differences of the row `1037` pass on the stored numbers of the
rows `1035`, `1036`, `1037`, `1038`, `1039`. -/
theorem fourth1037 :
    fourthInner entries1035 entries1036 entries1037 entries1038 entries1039 = true := by
  cega

/-- The tests of the fourth differences of the row `1038` pass on the stored numbers of the
rows `1036`, `1037`, `1038`, `1039`, `1040`. -/
theorem fourth1038 :
    fourthInner entries1036 entries1037 entries1038 entries1039 entries1040 = true := by
  cega

/-- The tests of the fourth differences of the row `1039` pass on the stored numbers of the
rows `1037`, `1038`, `1039`, `1040`, `1041`. -/
theorem fourth1039 :
    fourthInner entries1037 entries1038 entries1039 entries1040 entries1041 = true := by
  cega

/-- The test `fourthTest j` passes for `1032 ≤ j ≤ 1039`. -/
theorem fourth129_spec (j : ℕ) (ha : 1032 ≤ j) (hb : j ≤ 1039) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1030_eq entries1031_eq entries1032_eq entries1033_eq entries1034_eq
      fourth1032
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1031_eq entries1032_eq entries1033_eq entries1034_eq entries1035_eq
      fourth1033
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1032_eq entries1033_eq entries1034_eq entries1035_eq entries1036_eq
      fourth1034
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1033_eq entries1034_eq entries1035_eq entries1036_eq entries1037_eq
      fourth1035
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1034_eq entries1035_eq entries1036_eq entries1037_eq entries1038_eq
      fourth1036
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1035_eq entries1036_eq entries1037_eq entries1038_eq entries1039_eq
      fourth1037
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1036_eq entries1037_eq entries1038_eq entries1039_eq entries1040_eq
      fourth1038
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1037_eq entries1038_eq entries1039_eq entries1040_eq entries1041_eq
      fourth1039

end NavierStokes.Nonuniqueness.Exact.November.Strain
