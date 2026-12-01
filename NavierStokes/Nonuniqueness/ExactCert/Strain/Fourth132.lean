/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries131
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries132
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries133
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth124

/-!
# The rows 1056 to 1063 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1056` to `1063` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1056` to `fourth1063` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth132_spec` (one example): `fourthTest j` passes for the rows `1056` to `1063`.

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

/-- The tests of the fourth differences of the row `1056` pass on the stored numbers of the
rows `1054`, `1055`, `1056`, `1057`, `1058`. -/
theorem fourth1056 :
    fourthInner entries1054 entries1055 entries1056 entries1057 entries1058 = true := by
  cega

/-- The tests of the fourth differences of the row `1057` pass on the stored numbers of the
rows `1055`, `1056`, `1057`, `1058`, `1059`. -/
theorem fourth1057 :
    fourthInner entries1055 entries1056 entries1057 entries1058 entries1059 = true := by
  cega

/-- The tests of the fourth differences of the row `1058` pass on the stored numbers of the
rows `1056`, `1057`, `1058`, `1059`, `1060`. -/
theorem fourth1058 :
    fourthInner entries1056 entries1057 entries1058 entries1059 entries1060 = true := by
  cega

/-- The tests of the fourth differences of the row `1059` pass on the stored numbers of the
rows `1057`, `1058`, `1059`, `1060`, `1061`. -/
theorem fourth1059 :
    fourthInner entries1057 entries1058 entries1059 entries1060 entries1061 = true := by
  cega

/-- The tests of the fourth differences of the row `1060` pass on the stored numbers of the
rows `1058`, `1059`, `1060`, `1061`, `1062`. -/
theorem fourth1060 :
    fourthInner entries1058 entries1059 entries1060 entries1061 entries1062 = true := by
  cega

/-- The tests of the fourth differences of the row `1061` pass on the stored numbers of the
rows `1059`, `1060`, `1061`, `1062`, `1063`. -/
theorem fourth1061 :
    fourthInner entries1059 entries1060 entries1061 entries1062 entries1063 = true := by
  cega

/-- The tests of the fourth differences of the row `1062` pass on the stored numbers of the
rows `1060`, `1061`, `1062`, `1063`, `1064`. -/
theorem fourth1062 :
    fourthInner entries1060 entries1061 entries1062 entries1063 entries1064 = true := by
  cega

/-- The tests of the fourth differences of the row `1063` pass on the stored numbers of the
rows `1061`, `1062`, `1063`, `1064`, `1065`. -/
theorem fourth1063 :
    fourthInner entries1061 entries1062 entries1063 entries1064 entries1065 = true := by
  cega

/-- The test `fourthTest j` passes for `1056 ≤ j ≤ 1063`. -/
theorem fourth132_spec (j : ℕ) (ha : 1056 ≤ j) (hb : j ≤ 1063) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1054_eq entries1055_eq entries1056_eq entries1057_eq entries1058_eq
      fourth1056
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1055_eq entries1056_eq entries1057_eq entries1058_eq entries1059_eq
      fourth1057
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1056_eq entries1057_eq entries1058_eq entries1059_eq entries1060_eq
      fourth1058
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1057_eq entries1058_eq entries1059_eq entries1060_eq entries1061_eq
      fourth1059
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1058_eq entries1059_eq entries1060_eq entries1061_eq entries1062_eq
      fourth1060
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1059_eq entries1060_eq entries1061_eq entries1062_eq entries1063_eq
      fourth1061
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1060_eq entries1061_eq entries1062_eq entries1063_eq entries1064_eq
      fourth1062
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1061_eq entries1062_eq entries1063_eq entries1064_eq entries1065_eq
      fourth1063

end NavierStokes.Nonuniqueness.Exact.November.Strain
