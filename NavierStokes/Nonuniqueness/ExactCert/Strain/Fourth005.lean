/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries004
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries005
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries006
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes

/-!
# The rows 40 to 47 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `40` to `47` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row.

## Main results

* `fourth0040` to `fourth0047` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth005_spec` (one example): `fourthTest j` passes for the rows `40` to `47`.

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

/-- The tests of the fourth differences of the row `40` pass on the stored numbers of the
rows `38`, `39`, `40`, `41`, `42`. -/
theorem fourth0040 :
    fourthInner entries0038 entries0039 entries0040 entries0041 entries0042 = true := by
  cega

/-- The tests of the fourth differences of the row `41` pass on the stored numbers of the
rows `39`, `40`, `41`, `42`, `43`. -/
theorem fourth0041 :
    fourthInner entries0039 entries0040 entries0041 entries0042 entries0043 = true := by
  cega

/-- The tests of the fourth differences of the row `42` pass on the stored numbers of the
rows `40`, `41`, `42`, `43`, `44`. -/
theorem fourth0042 :
    fourthInner entries0040 entries0041 entries0042 entries0043 entries0044 = true := by
  cega

/-- The tests of the fourth differences of the row `43` pass on the stored numbers of the
rows `41`, `42`, `43`, `44`, `45`. -/
theorem fourth0043 :
    fourthInner entries0041 entries0042 entries0043 entries0044 entries0045 = true := by
  cega

/-- The tests of the fourth differences of the row `44` pass on the stored numbers of the
rows `42`, `43`, `44`, `45`, `46`. -/
theorem fourth0044 :
    fourthInner entries0042 entries0043 entries0044 entries0045 entries0046 = true := by
  cega

/-- The tests of the fourth differences of the row `45` pass on the stored numbers of the
rows `43`, `44`, `45`, `46`, `47`. -/
theorem fourth0045 :
    fourthInner entries0043 entries0044 entries0045 entries0046 entries0047 = true := by
  cega

/-- The tests of the fourth differences of the row `46` pass on the stored numbers of the
rows `44`, `45`, `46`, `47`, `48`. -/
theorem fourth0046 :
    fourthInner entries0044 entries0045 entries0046 entries0047 entries0048 = true := by
  cega

/-- The tests of the fourth differences of the row `47` pass on the stored numbers of the
rows `45`, `46`, `47`, `48`, `49`. -/
theorem fourth0047 :
    fourthInner entries0045 entries0046 entries0047 entries0048 entries0049 = true := by
  cega

/-- The test `fourthTest j` passes for `40 ≤ j ≤ 47`. -/
theorem fourth005_spec (j : ℕ) (ha : 40 ≤ j) (hb : j ≤ 47) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0038_eq entries0039_eq entries0040_eq entries0041_eq entries0042_eq
      fourth0040
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0039_eq entries0040_eq entries0041_eq entries0042_eq entries0043_eq
      fourth0041
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0040_eq entries0041_eq entries0042_eq entries0043_eq entries0044_eq
      fourth0042
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0041_eq entries0042_eq entries0043_eq entries0044_eq entries0045_eq
      fourth0043
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0042_eq entries0043_eq entries0044_eq entries0045_eq entries0046_eq
      fourth0044
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0043_eq entries0044_eq entries0045_eq entries0046_eq entries0047_eq
      fourth0045
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0044_eq entries0045_eq entries0046_eq entries0047_eq entries0048_eq
      fourth0046
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0045_eq entries0046_eq entries0047_eq entries0048_eq entries0049_eq
      fourth0047

end NavierStokes.Nonuniqueness.Exact.November.Strain
