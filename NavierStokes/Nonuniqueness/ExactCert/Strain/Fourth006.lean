/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries005
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries006
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries007
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes

/-!
# The rows 48 to 55 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `48` to `55` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row.

## Main results

* `fourth0048` to `fourth0055` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth006_spec` (one example): `fourthTest j` passes for the rows `48` to `55`.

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

/-- The tests of the fourth differences of the row `48` pass on the stored numbers of the
rows `46`, `47`, `48`, `49`, `50`. -/
theorem fourth0048 :
    fourthInner entries0046 entries0047 entries0048 entries0049 entries0050 = true := by
  cega

/-- The tests of the fourth differences of the row `49` pass on the stored numbers of the
rows `47`, `48`, `49`, `50`, `51`. -/
theorem fourth0049 :
    fourthInner entries0047 entries0048 entries0049 entries0050 entries0051 = true := by
  cega

/-- The tests of the fourth differences of the row `50` pass on the stored numbers of the
rows `48`, `49`, `50`, `51`, `52`. -/
theorem fourth0050 :
    fourthInner entries0048 entries0049 entries0050 entries0051 entries0052 = true := by
  cega

/-- The tests of the fourth differences of the row `51` pass on the stored numbers of the
rows `49`, `50`, `51`, `52`, `53`. -/
theorem fourth0051 :
    fourthInner entries0049 entries0050 entries0051 entries0052 entries0053 = true := by
  cega

/-- The tests of the fourth differences of the row `52` pass on the stored numbers of the
rows `50`, `51`, `52`, `53`, `54`. -/
theorem fourth0052 :
    fourthInner entries0050 entries0051 entries0052 entries0053 entries0054 = true := by
  cega

/-- The tests of the fourth differences of the row `53` pass on the stored numbers of the
rows `51`, `52`, `53`, `54`, `55`. -/
theorem fourth0053 :
    fourthInner entries0051 entries0052 entries0053 entries0054 entries0055 = true := by
  cega

/-- The tests of the fourth differences of the row `54` pass on the stored numbers of the
rows `52`, `53`, `54`, `55`, `56`. -/
theorem fourth0054 :
    fourthInner entries0052 entries0053 entries0054 entries0055 entries0056 = true := by
  cega

/-- The tests of the fourth differences of the row `55` pass on the stored numbers of the
rows `53`, `54`, `55`, `56`, `57`. -/
theorem fourth0055 :
    fourthInner entries0053 entries0054 entries0055 entries0056 entries0057 = true := by
  cega

/-- The test `fourthTest j` passes for `48 ≤ j ≤ 55`. -/
theorem fourth006_spec (j : ℕ) (ha : 48 ≤ j) (hb : j ≤ 55) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0046_eq entries0047_eq entries0048_eq entries0049_eq entries0050_eq
      fourth0048
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0047_eq entries0048_eq entries0049_eq entries0050_eq entries0051_eq
      fourth0049
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0048_eq entries0049_eq entries0050_eq entries0051_eq entries0052_eq
      fourth0050
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0049_eq entries0050_eq entries0051_eq entries0052_eq entries0053_eq
      fourth0051
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0050_eq entries0051_eq entries0052_eq entries0053_eq entries0054_eq
      fourth0052
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0051_eq entries0052_eq entries0053_eq entries0054_eq entries0055_eq
      fourth0053
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0052_eq entries0053_eq entries0054_eq entries0055_eq entries0056_eq
      fourth0054
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0053_eq entries0054_eq entries0055_eq entries0056_eq entries0057_eq
      fourth0055

end NavierStokes.Nonuniqueness.Exact.November.Strain
