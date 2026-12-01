/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries000
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries001
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries002
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes

/-!
# The rows 8 to 15 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `8` to `15` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row.

## Main results

* `fourth0008` to `fourth0015` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth001_spec` (one example): `fourthTest j` passes for the rows `8` to `15`.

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

/-- The tests of the fourth differences of the row `8` pass on the stored numbers of the
rows `6`, `7`, `8`, `9`, `10`. -/
theorem fourth0008 :
    fourthInner entries0006 entries0007 entries0008 entries0009 entries0010 = true := by
  cega

/-- The tests of the fourth differences of the row `9` pass on the stored numbers of the
rows `7`, `8`, `9`, `10`, `11`. -/
theorem fourth0009 :
    fourthInner entries0007 entries0008 entries0009 entries0010 entries0011 = true := by
  cega

/-- The tests of the fourth differences of the row `10` pass on the stored numbers of the
rows `8`, `9`, `10`, `11`, `12`. -/
theorem fourth0010 :
    fourthInner entries0008 entries0009 entries0010 entries0011 entries0012 = true := by
  cega

/-- The tests of the fourth differences of the row `11` pass on the stored numbers of the
rows `9`, `10`, `11`, `12`, `13`. -/
theorem fourth0011 :
    fourthInner entries0009 entries0010 entries0011 entries0012 entries0013 = true := by
  cega

/-- The tests of the fourth differences of the row `12` pass on the stored numbers of the
rows `10`, `11`, `12`, `13`, `14`. -/
theorem fourth0012 :
    fourthInner entries0010 entries0011 entries0012 entries0013 entries0014 = true := by
  cega

/-- The tests of the fourth differences of the row `13` pass on the stored numbers of the
rows `11`, `12`, `13`, `14`, `15`. -/
theorem fourth0013 :
    fourthInner entries0011 entries0012 entries0013 entries0014 entries0015 = true := by
  cega

/-- The tests of the fourth differences of the row `14` pass on the stored numbers of the
rows `12`, `13`, `14`, `15`, `16`. -/
theorem fourth0014 :
    fourthInner entries0012 entries0013 entries0014 entries0015 entries0016 = true := by
  cega

/-- The tests of the fourth differences of the row `15` pass on the stored numbers of the
rows `13`, `14`, `15`, `16`, `17`. -/
theorem fourth0015 :
    fourthInner entries0013 entries0014 entries0015 entries0016 entries0017 = true := by
  cega

/-- The test `fourthTest j` passes for `8 ≤ j ≤ 15`. -/
theorem fourth001_spec (j : ℕ) (ha : 8 ≤ j) (hb : j ≤ 15) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0006_eq entries0007_eq entries0008_eq entries0009_eq entries0010_eq
      fourth0008
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0007_eq entries0008_eq entries0009_eq entries0010_eq entries0011_eq
      fourth0009
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0008_eq entries0009_eq entries0010_eq entries0011_eq entries0012_eq
      fourth0010
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0009_eq entries0010_eq entries0011_eq entries0012_eq entries0013_eq
      fourth0011
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0010_eq entries0011_eq entries0012_eq entries0013_eq entries0014_eq
      fourth0012
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0011_eq entries0012_eq entries0013_eq entries0014_eq entries0015_eq
      fourth0013
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0012_eq entries0013_eq entries0014_eq entries0015_eq entries0016_eq
      fourth0014
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0013_eq entries0014_eq entries0015_eq entries0016_eq entries0017_eq
      fourth0015

end NavierStokes.Nonuniqueness.Exact.November.Strain
