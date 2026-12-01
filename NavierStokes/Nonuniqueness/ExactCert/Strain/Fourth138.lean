/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries137
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries138
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries139
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth130

/-!
# The rows 1104 to 1111 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1104` to `1111` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1104` to `fourth1111` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth138_spec` (one example): `fourthTest j` passes for the rows `1104` to `1111`.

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

/-- The tests of the fourth differences of the row `1104` pass on the stored numbers of the
rows `1102`, `1103`, `1104`, `1105`, `1106`. -/
theorem fourth1104 :
    fourthInner entries1102 entries1103 entries1104 entries1105 entries1106 = true := by
  cega

/-- The tests of the fourth differences of the row `1105` pass on the stored numbers of the
rows `1103`, `1104`, `1105`, `1106`, `1107`. -/
theorem fourth1105 :
    fourthInner entries1103 entries1104 entries1105 entries1106 entries1107 = true := by
  cega

/-- The tests of the fourth differences of the row `1106` pass on the stored numbers of the
rows `1104`, `1105`, `1106`, `1107`, `1108`. -/
theorem fourth1106 :
    fourthInner entries1104 entries1105 entries1106 entries1107 entries1108 = true := by
  cega

/-- The tests of the fourth differences of the row `1107` pass on the stored numbers of the
rows `1105`, `1106`, `1107`, `1108`, `1109`. -/
theorem fourth1107 :
    fourthInner entries1105 entries1106 entries1107 entries1108 entries1109 = true := by
  cega

/-- The tests of the fourth differences of the row `1108` pass on the stored numbers of the
rows `1106`, `1107`, `1108`, `1109`, `1110`. -/
theorem fourth1108 :
    fourthInner entries1106 entries1107 entries1108 entries1109 entries1110 = true := by
  cega

/-- The tests of the fourth differences of the row `1109` pass on the stored numbers of the
rows `1107`, `1108`, `1109`, `1110`, `1111`. -/
theorem fourth1109 :
    fourthInner entries1107 entries1108 entries1109 entries1110 entries1111 = true := by
  cega

/-- The tests of the fourth differences of the row `1110` pass on the stored numbers of the
rows `1108`, `1109`, `1110`, `1111`, `1112`. -/
theorem fourth1110 :
    fourthInner entries1108 entries1109 entries1110 entries1111 entries1112 = true := by
  cega

/-- The tests of the fourth differences of the row `1111` pass on the stored numbers of the
rows `1109`, `1110`, `1111`, `1112`, `1113`. -/
theorem fourth1111 :
    fourthInner entries1109 entries1110 entries1111 entries1112 entries1113 = true := by
  cega

/-- The test `fourthTest j` passes for `1104 ≤ j ≤ 1111`. -/
theorem fourth138_spec (j : ℕ) (ha : 1104 ≤ j) (hb : j ≤ 1111) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1102_eq entries1103_eq entries1104_eq entries1105_eq entries1106_eq
      fourth1104
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1103_eq entries1104_eq entries1105_eq entries1106_eq entries1107_eq
      fourth1105
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1104_eq entries1105_eq entries1106_eq entries1107_eq entries1108_eq
      fourth1106
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1105_eq entries1106_eq entries1107_eq entries1108_eq entries1109_eq
      fourth1107
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1106_eq entries1107_eq entries1108_eq entries1109_eq entries1110_eq
      fourth1108
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1107_eq entries1108_eq entries1109_eq entries1110_eq entries1111_eq
      fourth1109
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1108_eq entries1109_eq entries1110_eq entries1111_eq entries1112_eq
      fourth1110
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1109_eq entries1110_eq entries1111_eq entries1112_eq entries1113_eq
      fourth1111

end NavierStokes.Nonuniqueness.Exact.November.Strain
