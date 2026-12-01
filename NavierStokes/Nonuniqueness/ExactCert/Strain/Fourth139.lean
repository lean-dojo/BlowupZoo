/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries138
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries139
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries140
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth131

/-!
# The rows 1112 to 1119 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1112` to `1119` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1112` to `fourth1119` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth139_spec` (one example): `fourthTest j` passes for the rows `1112` to `1119`.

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

/-- The tests of the fourth differences of the row `1112` pass on the stored numbers of the
rows `1110`, `1111`, `1112`, `1113`, `1114`. -/
theorem fourth1112 :
    fourthInner entries1110 entries1111 entries1112 entries1113 entries1114 = true := by
  cega

/-- The tests of the fourth differences of the row `1113` pass on the stored numbers of the
rows `1111`, `1112`, `1113`, `1114`, `1115`. -/
theorem fourth1113 :
    fourthInner entries1111 entries1112 entries1113 entries1114 entries1115 = true := by
  cega

/-- The tests of the fourth differences of the row `1114` pass on the stored numbers of the
rows `1112`, `1113`, `1114`, `1115`, `1116`. -/
theorem fourth1114 :
    fourthInner entries1112 entries1113 entries1114 entries1115 entries1116 = true := by
  cega

/-- The tests of the fourth differences of the row `1115` pass on the stored numbers of the
rows `1113`, `1114`, `1115`, `1116`, `1117`. -/
theorem fourth1115 :
    fourthInner entries1113 entries1114 entries1115 entries1116 entries1117 = true := by
  cega

/-- The tests of the fourth differences of the row `1116` pass on the stored numbers of the
rows `1114`, `1115`, `1116`, `1117`, `1118`. -/
theorem fourth1116 :
    fourthInner entries1114 entries1115 entries1116 entries1117 entries1118 = true := by
  cega

/-- The tests of the fourth differences of the row `1117` pass on the stored numbers of the
rows `1115`, `1116`, `1117`, `1118`, `1119`. -/
theorem fourth1117 :
    fourthInner entries1115 entries1116 entries1117 entries1118 entries1119 = true := by
  cega

/-- The tests of the fourth differences of the row `1118` pass on the stored numbers of the
rows `1116`, `1117`, `1118`, `1119`, `1120`. -/
theorem fourth1118 :
    fourthInner entries1116 entries1117 entries1118 entries1119 entries1120 = true := by
  cega

/-- The tests of the fourth differences of the row `1119` pass on the stored numbers of the
rows `1117`, `1118`, `1119`, `1120`, `1121`. -/
theorem fourth1119 :
    fourthInner entries1117 entries1118 entries1119 entries1120 entries1121 = true := by
  cega

/-- The test `fourthTest j` passes for `1112 ≤ j ≤ 1119`. -/
theorem fourth139_spec (j : ℕ) (ha : 1112 ≤ j) (hb : j ≤ 1119) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1110_eq entries1111_eq entries1112_eq entries1113_eq entries1114_eq
      fourth1112
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1111_eq entries1112_eq entries1113_eq entries1114_eq entries1115_eq
      fourth1113
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1112_eq entries1113_eq entries1114_eq entries1115_eq entries1116_eq
      fourth1114
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1113_eq entries1114_eq entries1115_eq entries1116_eq entries1117_eq
      fourth1115
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1114_eq entries1115_eq entries1116_eq entries1117_eq entries1118_eq
      fourth1116
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1115_eq entries1116_eq entries1117_eq entries1118_eq entries1119_eq
      fourth1117
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1116_eq entries1117_eq entries1118_eq entries1119_eq entries1120_eq
      fourth1118
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1117_eq entries1118_eq entries1119_eq entries1120_eq entries1121_eq
      fourth1119

end NavierStokes.Nonuniqueness.Exact.November.Strain
