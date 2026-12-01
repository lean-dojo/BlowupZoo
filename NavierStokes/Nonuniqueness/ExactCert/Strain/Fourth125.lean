/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries124
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries125
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries126
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth117

/-!
# The rows 1000 to 1007 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1000` to `1007` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1000` to `fourth1007` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth125_spec` (one example): `fourthTest j` passes for the rows `1000` to `1007`.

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

/-- The tests of the fourth differences of the row `1000` pass on the stored numbers of the
rows `998`, `999`, `1000`, `1001`, `1002`. -/
theorem fourth1000 :
    fourthInner entries0998 entries0999 entries1000 entries1001 entries1002 = true := by
  cega

/-- The tests of the fourth differences of the row `1001` pass on the stored numbers of the
rows `999`, `1000`, `1001`, `1002`, `1003`. -/
theorem fourth1001 :
    fourthInner entries0999 entries1000 entries1001 entries1002 entries1003 = true := by
  cega

/-- The tests of the fourth differences of the row `1002` pass on the stored numbers of the
rows `1000`, `1001`, `1002`, `1003`, `1004`. -/
theorem fourth1002 :
    fourthInner entries1000 entries1001 entries1002 entries1003 entries1004 = true := by
  cega

/-- The tests of the fourth differences of the row `1003` pass on the stored numbers of the
rows `1001`, `1002`, `1003`, `1004`, `1005`. -/
theorem fourth1003 :
    fourthInner entries1001 entries1002 entries1003 entries1004 entries1005 = true := by
  cega

/-- The tests of the fourth differences of the row `1004` pass on the stored numbers of the
rows `1002`, `1003`, `1004`, `1005`, `1006`. -/
theorem fourth1004 :
    fourthInner entries1002 entries1003 entries1004 entries1005 entries1006 = true := by
  cega

/-- The tests of the fourth differences of the row `1005` pass on the stored numbers of the
rows `1003`, `1004`, `1005`, `1006`, `1007`. -/
theorem fourth1005 :
    fourthInner entries1003 entries1004 entries1005 entries1006 entries1007 = true := by
  cega

/-- The tests of the fourth differences of the row `1006` pass on the stored numbers of the
rows `1004`, `1005`, `1006`, `1007`, `1008`. -/
theorem fourth1006 :
    fourthInner entries1004 entries1005 entries1006 entries1007 entries1008 = true := by
  cega

/-- The tests of the fourth differences of the row `1007` pass on the stored numbers of the
rows `1005`, `1006`, `1007`, `1008`, `1009`. -/
theorem fourth1007 :
    fourthInner entries1005 entries1006 entries1007 entries1008 entries1009 = true := by
  cega

/-- The test `fourthTest j` passes for `1000 ≤ j ≤ 1007`. -/
theorem fourth125_spec (j : ℕ) (ha : 1000 ≤ j) (hb : j ≤ 1007) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0998_eq entries0999_eq entries1000_eq entries1001_eq entries1002_eq
      fourth1000
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0999_eq entries1000_eq entries1001_eq entries1002_eq entries1003_eq
      fourth1001
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1000_eq entries1001_eq entries1002_eq entries1003_eq entries1004_eq
      fourth1002
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1001_eq entries1002_eq entries1003_eq entries1004_eq entries1005_eq
      fourth1003
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1002_eq entries1003_eq entries1004_eq entries1005_eq entries1006_eq
      fourth1004
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1003_eq entries1004_eq entries1005_eq entries1006_eq entries1007_eq
      fourth1005
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1004_eq entries1005_eq entries1006_eq entries1007_eq entries1008_eq
      fourth1006
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1005_eq entries1006_eq entries1007_eq entries1008_eq entries1009_eq
      fourth1007

end NavierStokes.Nonuniqueness.Exact.November.Strain
