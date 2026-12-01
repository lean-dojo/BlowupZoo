/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries003
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries004
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries005
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes

/-!
# The rows 32 to 39 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `32` to `39` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row.

## Main results

* `fourth0032` to `fourth0039` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth004_spec` (one example): `fourthTest j` passes for the rows `32` to `39`.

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

/-- The tests of the fourth differences of the row `32` pass on the stored numbers of the
rows `30`, `31`, `32`, `33`, `34`. -/
theorem fourth0032 :
    fourthInner entries0030 entries0031 entries0032 entries0033 entries0034 = true := by
  cega

/-- The tests of the fourth differences of the row `33` pass on the stored numbers of the
rows `31`, `32`, `33`, `34`, `35`. -/
theorem fourth0033 :
    fourthInner entries0031 entries0032 entries0033 entries0034 entries0035 = true := by
  cega

/-- The tests of the fourth differences of the row `34` pass on the stored numbers of the
rows `32`, `33`, `34`, `35`, `36`. -/
theorem fourth0034 :
    fourthInner entries0032 entries0033 entries0034 entries0035 entries0036 = true := by
  cega

/-- The tests of the fourth differences of the row `35` pass on the stored numbers of the
rows `33`, `34`, `35`, `36`, `37`. -/
theorem fourth0035 :
    fourthInner entries0033 entries0034 entries0035 entries0036 entries0037 = true := by
  cega

/-- The tests of the fourth differences of the row `36` pass on the stored numbers of the
rows `34`, `35`, `36`, `37`, `38`. -/
theorem fourth0036 :
    fourthInner entries0034 entries0035 entries0036 entries0037 entries0038 = true := by
  cega

/-- The tests of the fourth differences of the row `37` pass on the stored numbers of the
rows `35`, `36`, `37`, `38`, `39`. -/
theorem fourth0037 :
    fourthInner entries0035 entries0036 entries0037 entries0038 entries0039 = true := by
  cega

/-- The tests of the fourth differences of the row `38` pass on the stored numbers of the
rows `36`, `37`, `38`, `39`, `40`. -/
theorem fourth0038 :
    fourthInner entries0036 entries0037 entries0038 entries0039 entries0040 = true := by
  cega

/-- The tests of the fourth differences of the row `39` pass on the stored numbers of the
rows `37`, `38`, `39`, `40`, `41`. -/
theorem fourth0039 :
    fourthInner entries0037 entries0038 entries0039 entries0040 entries0041 = true := by
  cega

/-- The test `fourthTest j` passes for `32 ≤ j ≤ 39`. -/
theorem fourth004_spec (j : ℕ) (ha : 32 ≤ j) (hb : j ≤ 39) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0030_eq entries0031_eq entries0032_eq entries0033_eq entries0034_eq
      fourth0032
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0031_eq entries0032_eq entries0033_eq entries0034_eq entries0035_eq
      fourth0033
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0032_eq entries0033_eq entries0034_eq entries0035_eq entries0036_eq
      fourth0034
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0033_eq entries0034_eq entries0035_eq entries0036_eq entries0037_eq
      fourth0035
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0034_eq entries0035_eq entries0036_eq entries0037_eq entries0038_eq
      fourth0036
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0035_eq entries0036_eq entries0037_eq entries0038_eq entries0039_eq
      fourth0037
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0036_eq entries0037_eq entries0038_eq entries0039_eq entries0040_eq
      fourth0038
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0037_eq entries0038_eq entries0039_eq entries0040_eq entries0041_eq
      fourth0039

end NavierStokes.Nonuniqueness.Exact.November.Strain
