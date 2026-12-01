/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries127
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries128
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries129
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth120

/-!
# The rows 1024 to 1031 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1024` to `1031` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1024` to `fourth1031` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth128_spec` (one example): `fourthTest j` passes for the rows `1024` to `1031`.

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

/-- The tests of the fourth differences of the row `1024` pass on the stored numbers of the
rows `1022`, `1023`, `1024`, `1025`, `1026`. -/
theorem fourth1024 :
    fourthInner entries1022 entries1023 entries1024 entries1025 entries1026 = true := by
  cega

/-- The tests of the fourth differences of the row `1025` pass on the stored numbers of the
rows `1023`, `1024`, `1025`, `1026`, `1027`. -/
theorem fourth1025 :
    fourthInner entries1023 entries1024 entries1025 entries1026 entries1027 = true := by
  cega

/-- The tests of the fourth differences of the row `1026` pass on the stored numbers of the
rows `1024`, `1025`, `1026`, `1027`, `1028`. -/
theorem fourth1026 :
    fourthInner entries1024 entries1025 entries1026 entries1027 entries1028 = true := by
  cega

/-- The tests of the fourth differences of the row `1027` pass on the stored numbers of the
rows `1025`, `1026`, `1027`, `1028`, `1029`. -/
theorem fourth1027 :
    fourthInner entries1025 entries1026 entries1027 entries1028 entries1029 = true := by
  cega

/-- The tests of the fourth differences of the row `1028` pass on the stored numbers of the
rows `1026`, `1027`, `1028`, `1029`, `1030`. -/
theorem fourth1028 :
    fourthInner entries1026 entries1027 entries1028 entries1029 entries1030 = true := by
  cega

/-- The tests of the fourth differences of the row `1029` pass on the stored numbers of the
rows `1027`, `1028`, `1029`, `1030`, `1031`. -/
theorem fourth1029 :
    fourthInner entries1027 entries1028 entries1029 entries1030 entries1031 = true := by
  cega

/-- The tests of the fourth differences of the row `1030` pass on the stored numbers of the
rows `1028`, `1029`, `1030`, `1031`, `1032`. -/
theorem fourth1030 :
    fourthInner entries1028 entries1029 entries1030 entries1031 entries1032 = true := by
  cega

/-- The tests of the fourth differences of the row `1031` pass on the stored numbers of the
rows `1029`, `1030`, `1031`, `1032`, `1033`. -/
theorem fourth1031 :
    fourthInner entries1029 entries1030 entries1031 entries1032 entries1033 = true := by
  cega

/-- The test `fourthTest j` passes for `1024 ≤ j ≤ 1031`. -/
theorem fourth128_spec (j : ℕ) (ha : 1024 ≤ j) (hb : j ≤ 1031) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1022_eq entries1023_eq entries1024_eq entries1025_eq entries1026_eq
      fourth1024
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1023_eq entries1024_eq entries1025_eq entries1026_eq entries1027_eq
      fourth1025
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1024_eq entries1025_eq entries1026_eq entries1027_eq entries1028_eq
      fourth1026
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1025_eq entries1026_eq entries1027_eq entries1028_eq entries1029_eq
      fourth1027
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1026_eq entries1027_eq entries1028_eq entries1029_eq entries1030_eq
      fourth1028
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1027_eq entries1028_eq entries1029_eq entries1030_eq entries1031_eq
      fourth1029
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1028_eq entries1029_eq entries1030_eq entries1031_eq entries1032_eq
      fourth1030
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1029_eq entries1030_eq entries1031_eq entries1032_eq entries1033_eq
      fourth1031

end NavierStokes.Nonuniqueness.Exact.November.Strain
