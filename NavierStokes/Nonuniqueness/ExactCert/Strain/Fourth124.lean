/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries123
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries124
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries125
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth116

/-!
# The rows 992 to 999 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `992` to `999` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0992` to `fourth0999` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth124_spec` (one example): `fourthTest j` passes for the rows `992` to `999`.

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

/-- The tests of the fourth differences of the row `992` pass on the stored numbers of the
rows `990`, `991`, `992`, `993`, `994`. -/
theorem fourth0992 :
    fourthInner entries0990 entries0991 entries0992 entries0993 entries0994 = true := by
  cega

/-- The tests of the fourth differences of the row `993` pass on the stored numbers of the
rows `991`, `992`, `993`, `994`, `995`. -/
theorem fourth0993 :
    fourthInner entries0991 entries0992 entries0993 entries0994 entries0995 = true := by
  cega

/-- The tests of the fourth differences of the row `994` pass on the stored numbers of the
rows `992`, `993`, `994`, `995`, `996`. -/
theorem fourth0994 :
    fourthInner entries0992 entries0993 entries0994 entries0995 entries0996 = true := by
  cega

/-- The tests of the fourth differences of the row `995` pass on the stored numbers of the
rows `993`, `994`, `995`, `996`, `997`. -/
theorem fourth0995 :
    fourthInner entries0993 entries0994 entries0995 entries0996 entries0997 = true := by
  cega

/-- The tests of the fourth differences of the row `996` pass on the stored numbers of the
rows `994`, `995`, `996`, `997`, `998`. -/
theorem fourth0996 :
    fourthInner entries0994 entries0995 entries0996 entries0997 entries0998 = true := by
  cega

/-- The tests of the fourth differences of the row `997` pass on the stored numbers of the
rows `995`, `996`, `997`, `998`, `999`. -/
theorem fourth0997 :
    fourthInner entries0995 entries0996 entries0997 entries0998 entries0999 = true := by
  cega

/-- The tests of the fourth differences of the row `998` pass on the stored numbers of the
rows `996`, `997`, `998`, `999`, `1000`. -/
theorem fourth0998 :
    fourthInner entries0996 entries0997 entries0998 entries0999 entries1000 = true := by
  cega

/-- The tests of the fourth differences of the row `999` pass on the stored numbers of the
rows `997`, `998`, `999`, `1000`, `1001`. -/
theorem fourth0999 :
    fourthInner entries0997 entries0998 entries0999 entries1000 entries1001 = true := by
  cega

/-- The test `fourthTest j` passes for `992 ≤ j ≤ 999`. -/
theorem fourth124_spec (j : ℕ) (ha : 992 ≤ j) (hb : j ≤ 999) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0990_eq entries0991_eq entries0992_eq entries0993_eq entries0994_eq
      fourth0992
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0991_eq entries0992_eq entries0993_eq entries0994_eq entries0995_eq
      fourth0993
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0992_eq entries0993_eq entries0994_eq entries0995_eq entries0996_eq
      fourth0994
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0993_eq entries0994_eq entries0995_eq entries0996_eq entries0997_eq
      fourth0995
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0994_eq entries0995_eq entries0996_eq entries0997_eq entries0998_eq
      fourth0996
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0995_eq entries0996_eq entries0997_eq entries0998_eq entries0999_eq
      fourth0997
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0996_eq entries0997_eq entries0998_eq entries0999_eq entries1000_eq
      fourth0998
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0997_eq entries0998_eq entries0999_eq entries1000_eq entries1001_eq
      fourth0999

end NavierStokes.Nonuniqueness.Exact.November.Strain
