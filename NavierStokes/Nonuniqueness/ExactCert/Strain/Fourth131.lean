/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries130
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries131
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries132
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth123

/-!
# The rows 1048 to 1055 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1048` to `1055` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1048` to `fourth1055` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth131_spec` (one example): `fourthTest j` passes for the rows `1048` to `1055`.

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

/-- The tests of the fourth differences of the row `1048` pass on the stored numbers of the
rows `1046`, `1047`, `1048`, `1049`, `1050`. -/
theorem fourth1048 :
    fourthInner entries1046 entries1047 entries1048 entries1049 entries1050 = true := by
  cega

/-- The tests of the fourth differences of the row `1049` pass on the stored numbers of the
rows `1047`, `1048`, `1049`, `1050`, `1051`. -/
theorem fourth1049 :
    fourthInner entries1047 entries1048 entries1049 entries1050 entries1051 = true := by
  cega

/-- The tests of the fourth differences of the row `1050` pass on the stored numbers of the
rows `1048`, `1049`, `1050`, `1051`, `1052`. -/
theorem fourth1050 :
    fourthInner entries1048 entries1049 entries1050 entries1051 entries1052 = true := by
  cega

/-- The tests of the fourth differences of the row `1051` pass on the stored numbers of the
rows `1049`, `1050`, `1051`, `1052`, `1053`. -/
theorem fourth1051 :
    fourthInner entries1049 entries1050 entries1051 entries1052 entries1053 = true := by
  cega

/-- The tests of the fourth differences of the row `1052` pass on the stored numbers of the
rows `1050`, `1051`, `1052`, `1053`, `1054`. -/
theorem fourth1052 :
    fourthInner entries1050 entries1051 entries1052 entries1053 entries1054 = true := by
  cega

/-- The tests of the fourth differences of the row `1053` pass on the stored numbers of the
rows `1051`, `1052`, `1053`, `1054`, `1055`. -/
theorem fourth1053 :
    fourthInner entries1051 entries1052 entries1053 entries1054 entries1055 = true := by
  cega

/-- The tests of the fourth differences of the row `1054` pass on the stored numbers of the
rows `1052`, `1053`, `1054`, `1055`, `1056`. -/
theorem fourth1054 :
    fourthInner entries1052 entries1053 entries1054 entries1055 entries1056 = true := by
  cega

/-- The tests of the fourth differences of the row `1055` pass on the stored numbers of the
rows `1053`, `1054`, `1055`, `1056`, `1057`. -/
theorem fourth1055 :
    fourthInner entries1053 entries1054 entries1055 entries1056 entries1057 = true := by
  cega

/-- The test `fourthTest j` passes for `1048 ≤ j ≤ 1055`. -/
theorem fourth131_spec (j : ℕ) (ha : 1048 ≤ j) (hb : j ≤ 1055) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1046_eq entries1047_eq entries1048_eq entries1049_eq entries1050_eq
      fourth1048
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1047_eq entries1048_eq entries1049_eq entries1050_eq entries1051_eq
      fourth1049
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1048_eq entries1049_eq entries1050_eq entries1051_eq entries1052_eq
      fourth1050
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1049_eq entries1050_eq entries1051_eq entries1052_eq entries1053_eq
      fourth1051
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1050_eq entries1051_eq entries1052_eq entries1053_eq entries1054_eq
      fourth1052
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1051_eq entries1052_eq entries1053_eq entries1054_eq entries1055_eq
      fourth1053
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1052_eq entries1053_eq entries1054_eq entries1055_eq entries1056_eq
      fourth1054
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1053_eq entries1054_eq entries1055_eq entries1056_eq entries1057_eq
      fourth1055

end NavierStokes.Nonuniqueness.Exact.November.Strain
