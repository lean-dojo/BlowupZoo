/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries002
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries003
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries004
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes

/-!
# The rows 24 to 31 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `24` to `31` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row.

## Main results

* `fourth0024` to `fourth0031` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth003_spec` (one example): `fourthTest j` passes for the rows `24` to `31`.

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

/-- The tests of the fourth differences of the row `24` pass on the stored numbers of the
rows `22`, `23`, `24`, `25`, `26`. -/
theorem fourth0024 :
    fourthInner entries0022 entries0023 entries0024 entries0025 entries0026 = true := by
  cega

/-- The tests of the fourth differences of the row `25` pass on the stored numbers of the
rows `23`, `24`, `25`, `26`, `27`. -/
theorem fourth0025 :
    fourthInner entries0023 entries0024 entries0025 entries0026 entries0027 = true := by
  cega

/-- The tests of the fourth differences of the row `26` pass on the stored numbers of the
rows `24`, `25`, `26`, `27`, `28`. -/
theorem fourth0026 :
    fourthInner entries0024 entries0025 entries0026 entries0027 entries0028 = true := by
  cega

/-- The tests of the fourth differences of the row `27` pass on the stored numbers of the
rows `25`, `26`, `27`, `28`, `29`. -/
theorem fourth0027 :
    fourthInner entries0025 entries0026 entries0027 entries0028 entries0029 = true := by
  cega

/-- The tests of the fourth differences of the row `28` pass on the stored numbers of the
rows `26`, `27`, `28`, `29`, `30`. -/
theorem fourth0028 :
    fourthInner entries0026 entries0027 entries0028 entries0029 entries0030 = true := by
  cega

/-- The tests of the fourth differences of the row `29` pass on the stored numbers of the
rows `27`, `28`, `29`, `30`, `31`. -/
theorem fourth0029 :
    fourthInner entries0027 entries0028 entries0029 entries0030 entries0031 = true := by
  cega

/-- The tests of the fourth differences of the row `30` pass on the stored numbers of the
rows `28`, `29`, `30`, `31`, `32`. -/
theorem fourth0030 :
    fourthInner entries0028 entries0029 entries0030 entries0031 entries0032 = true := by
  cega

/-- The tests of the fourth differences of the row `31` pass on the stored numbers of the
rows `29`, `30`, `31`, `32`, `33`. -/
theorem fourth0031 :
    fourthInner entries0029 entries0030 entries0031 entries0032 entries0033 = true := by
  cega

/-- The test `fourthTest j` passes for `24 ≤ j ≤ 31`. -/
theorem fourth003_spec (j : ℕ) (ha : 24 ≤ j) (hb : j ≤ 31) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0022_eq entries0023_eq entries0024_eq entries0025_eq entries0026_eq
      fourth0024
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0023_eq entries0024_eq entries0025_eq entries0026_eq entries0027_eq
      fourth0025
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0024_eq entries0025_eq entries0026_eq entries0027_eq entries0028_eq
      fourth0026
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0025_eq entries0026_eq entries0027_eq entries0028_eq entries0029_eq
      fourth0027
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0026_eq entries0027_eq entries0028_eq entries0029_eq entries0030_eq
      fourth0028
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0027_eq entries0028_eq entries0029_eq entries0030_eq entries0031_eq
      fourth0029
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0028_eq entries0029_eq entries0030_eq entries0031_eq entries0032_eq
      fourth0030
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0029_eq entries0030_eq entries0031_eq entries0032_eq entries0033_eq
      fourth0031

end NavierStokes.Nonuniqueness.Exact.November.Strain
