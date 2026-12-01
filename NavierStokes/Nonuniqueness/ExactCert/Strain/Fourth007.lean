/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries006
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries007
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries008
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes

/-!
# The rows 56 to 63 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `56` to `63` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row.

## Main results

* `fourth0056` to `fourth0063` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth007_spec` (one example): `fourthTest j` passes for the rows `56` to `63`.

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

/-- The tests of the fourth differences of the row `56` pass on the stored numbers of the
rows `54`, `55`, `56`, `57`, `58`. -/
theorem fourth0056 :
    fourthInner entries0054 entries0055 entries0056 entries0057 entries0058 = true := by
  cega

/-- The tests of the fourth differences of the row `57` pass on the stored numbers of the
rows `55`, `56`, `57`, `58`, `59`. -/
theorem fourth0057 :
    fourthInner entries0055 entries0056 entries0057 entries0058 entries0059 = true := by
  cega

/-- The tests of the fourth differences of the row `58` pass on the stored numbers of the
rows `56`, `57`, `58`, `59`, `60`. -/
theorem fourth0058 :
    fourthInner entries0056 entries0057 entries0058 entries0059 entries0060 = true := by
  cega

/-- The tests of the fourth differences of the row `59` pass on the stored numbers of the
rows `57`, `58`, `59`, `60`, `61`. -/
theorem fourth0059 :
    fourthInner entries0057 entries0058 entries0059 entries0060 entries0061 = true := by
  cega

/-- The tests of the fourth differences of the row `60` pass on the stored numbers of the
rows `58`, `59`, `60`, `61`, `62`. -/
theorem fourth0060 :
    fourthInner entries0058 entries0059 entries0060 entries0061 entries0062 = true := by
  cega

/-- The tests of the fourth differences of the row `61` pass on the stored numbers of the
rows `59`, `60`, `61`, `62`, `63`. -/
theorem fourth0061 :
    fourthInner entries0059 entries0060 entries0061 entries0062 entries0063 = true := by
  cega

/-- The tests of the fourth differences of the row `62` pass on the stored numbers of the
rows `60`, `61`, `62`, `63`, `64`. -/
theorem fourth0062 :
    fourthInner entries0060 entries0061 entries0062 entries0063 entries0064 = true := by
  cega

/-- The tests of the fourth differences of the row `63` pass on the stored numbers of the
rows `61`, `62`, `63`, `64`, `65`. -/
theorem fourth0063 :
    fourthInner entries0061 entries0062 entries0063 entries0064 entries0065 = true := by
  cega

/-- The test `fourthTest j` passes for `56 ≤ j ≤ 63`. -/
theorem fourth007_spec (j : ℕ) (ha : 56 ≤ j) (hb : j ≤ 63) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0054_eq entries0055_eq entries0056_eq entries0057_eq entries0058_eq
      fourth0056
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0055_eq entries0056_eq entries0057_eq entries0058_eq entries0059_eq
      fourth0057
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0056_eq entries0057_eq entries0058_eq entries0059_eq entries0060_eq
      fourth0058
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0057_eq entries0058_eq entries0059_eq entries0060_eq entries0061_eq
      fourth0059
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0058_eq entries0059_eq entries0060_eq entries0061_eq entries0062_eq
      fourth0060
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0059_eq entries0060_eq entries0061_eq entries0062_eq entries0063_eq
      fourth0061
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0060_eq entries0061_eq entries0062_eq entries0063_eq entries0064_eq
      fourth0062
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0061_eq entries0062_eq entries0063_eq entries0064_eq entries0065_eq
      fourth0063

end NavierStokes.Nonuniqueness.Exact.November.Strain
