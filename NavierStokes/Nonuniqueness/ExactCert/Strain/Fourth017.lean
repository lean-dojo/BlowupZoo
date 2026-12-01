/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries016
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries017
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries018
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth009

/-!
# The rows 136 to 143 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `136` to `143` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0136` to `fourth0143` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth017_spec` (one example): `fourthTest j` passes for the rows `136` to `143`.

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

/-- The tests of the fourth differences of the row `136` pass on the stored numbers of the
rows `134`, `135`, `136`, `137`, `138`. -/
theorem fourth0136 :
    fourthInner entries0134 entries0135 entries0136 entries0137 entries0138 = true := by
  cega

/-- The tests of the fourth differences of the row `137` pass on the stored numbers of the
rows `135`, `136`, `137`, `138`, `139`. -/
theorem fourth0137 :
    fourthInner entries0135 entries0136 entries0137 entries0138 entries0139 = true := by
  cega

/-- The tests of the fourth differences of the row `138` pass on the stored numbers of the
rows `136`, `137`, `138`, `139`, `140`. -/
theorem fourth0138 :
    fourthInner entries0136 entries0137 entries0138 entries0139 entries0140 = true := by
  cega

/-- The tests of the fourth differences of the row `139` pass on the stored numbers of the
rows `137`, `138`, `139`, `140`, `141`. -/
theorem fourth0139 :
    fourthInner entries0137 entries0138 entries0139 entries0140 entries0141 = true := by
  cega

/-- The tests of the fourth differences of the row `140` pass on the stored numbers of the
rows `138`, `139`, `140`, `141`, `142`. -/
theorem fourth0140 :
    fourthInner entries0138 entries0139 entries0140 entries0141 entries0142 = true := by
  cega

/-- The tests of the fourth differences of the row `141` pass on the stored numbers of the
rows `139`, `140`, `141`, `142`, `143`. -/
theorem fourth0141 :
    fourthInner entries0139 entries0140 entries0141 entries0142 entries0143 = true := by
  cega

/-- The tests of the fourth differences of the row `142` pass on the stored numbers of the
rows `140`, `141`, `142`, `143`, `144`. -/
theorem fourth0142 :
    fourthInner entries0140 entries0141 entries0142 entries0143 entries0144 = true := by
  cega

/-- The tests of the fourth differences of the row `143` pass on the stored numbers of the
rows `141`, `142`, `143`, `144`, `145`. -/
theorem fourth0143 :
    fourthInner entries0141 entries0142 entries0143 entries0144 entries0145 = true := by
  cega

/-- The test `fourthTest j` passes for `136 ≤ j ≤ 143`. -/
theorem fourth017_spec (j : ℕ) (ha : 136 ≤ j) (hb : j ≤ 143) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0134_eq entries0135_eq entries0136_eq entries0137_eq entries0138_eq
      fourth0136
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0135_eq entries0136_eq entries0137_eq entries0138_eq entries0139_eq
      fourth0137
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0136_eq entries0137_eq entries0138_eq entries0139_eq entries0140_eq
      fourth0138
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0137_eq entries0138_eq entries0139_eq entries0140_eq entries0141_eq
      fourth0139
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0138_eq entries0139_eq entries0140_eq entries0141_eq entries0142_eq
      fourth0140
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0139_eq entries0140_eq entries0141_eq entries0142_eq entries0143_eq
      fourth0141
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0140_eq entries0141_eq entries0142_eq entries0143_eq entries0144_eq
      fourth0142
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0141_eq entries0142_eq entries0143_eq entries0144_eq entries0145_eq
      fourth0143

end NavierStokes.Nonuniqueness.Exact.November.Strain
