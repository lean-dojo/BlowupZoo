/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries000
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries001
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes

/-!
# The rows 0 to 7 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `0` to `7` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row.

## Main results

* `fourth0000` to `fourth0007` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth000_spec` (one example): `fourthTest j` passes for the rows `0` to `7`.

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

/-- The tests of the fourth differences of the row `0` pass on the stored numbers of the
rows `2`, `1`, `0`, `1`, `2`. -/
theorem fourth0000 :
    fourthInner entries0002 entries0001 entries0000 entries0001 entries0002 = true := by
  cega

/-- The tests of the fourth differences of the row `1` pass on the stored numbers of the
rows `1`, `0`, `1`, `2`, `3`. -/
theorem fourth0001 :
    fourthInner entries0001 entries0000 entries0001 entries0002 entries0003 = true := by
  cega

/-- The tests of the fourth differences of the row `2` pass on the stored numbers of the
rows `0`, `1`, `2`, `3`, `4`. -/
theorem fourth0002 :
    fourthInner entries0000 entries0001 entries0002 entries0003 entries0004 = true := by
  cega

/-- The tests of the fourth differences of the row `3` pass on the stored numbers of the
rows `1`, `2`, `3`, `4`, `5`. -/
theorem fourth0003 :
    fourthInner entries0001 entries0002 entries0003 entries0004 entries0005 = true := by
  cega

/-- The tests of the fourth differences of the row `4` pass on the stored numbers of the
rows `2`, `3`, `4`, `5`, `6`. -/
theorem fourth0004 :
    fourthInner entries0002 entries0003 entries0004 entries0005 entries0006 = true := by
  cega

/-- The tests of the fourth differences of the row `5` pass on the stored numbers of the
rows `3`, `4`, `5`, `6`, `7`. -/
theorem fourth0005 :
    fourthInner entries0003 entries0004 entries0005 entries0006 entries0007 = true := by
  cega

/-- The tests of the fourth differences of the row `6` pass on the stored numbers of the
rows `4`, `5`, `6`, `7`, `8`. -/
theorem fourth0006 :
    fourthInner entries0004 entries0005 entries0006 entries0007 entries0008 = true := by
  cega

/-- The tests of the fourth differences of the row `7` pass on the stored numbers of the
rows `5`, `6`, `7`, `8`, `9`. -/
theorem fourth0007 :
    fourthInner entries0005 entries0006 entries0007 entries0008 entries0009 = true := by
  cega

/-- The test `fourthTest j` passes for `0 ≤ j ≤ 7`. -/
theorem fourth000_spec (j : ℕ) (ha : 0 ≤ j) (hb : j ≤ 7) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0002_eq entries0001_eq entries0000_eq entries0001_eq entries0002_eq
      fourth0000
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0001_eq entries0000_eq entries0001_eq entries0002_eq entries0003_eq
      fourth0001
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0000_eq entries0001_eq entries0002_eq entries0003_eq entries0004_eq
      fourth0002
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0001_eq entries0002_eq entries0003_eq entries0004_eq entries0005_eq
      fourth0003
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0002_eq entries0003_eq entries0004_eq entries0005_eq entries0006_eq
      fourth0004
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0003_eq entries0004_eq entries0005_eq entries0006_eq entries0007_eq
      fourth0005
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0004_eq entries0005_eq entries0006_eq entries0007_eq entries0008_eq
      fourth0006
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0005_eq entries0006_eq entries0007_eq entries0008_eq entries0009_eq
      fourth0007

end NavierStokes.Nonuniqueness.Exact.November.Strain
