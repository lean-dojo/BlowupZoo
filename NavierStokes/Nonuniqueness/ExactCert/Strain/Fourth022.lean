/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries021
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries022
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries023
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth014

/-!
# The rows 176 to 183 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `176` to `183` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0176` to `fourth0183` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth022_spec` (one example): `fourthTest j` passes for the rows `176` to `183`.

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

/-- The tests of the fourth differences of the row `176` pass on the stored numbers of the
rows `174`, `175`, `176`, `177`, `178`. -/
theorem fourth0176 :
    fourthInner entries0174 entries0175 entries0176 entries0177 entries0178 = true := by
  cega

/-- The tests of the fourth differences of the row `177` pass on the stored numbers of the
rows `175`, `176`, `177`, `178`, `179`. -/
theorem fourth0177 :
    fourthInner entries0175 entries0176 entries0177 entries0178 entries0179 = true := by
  cega

/-- The tests of the fourth differences of the row `178` pass on the stored numbers of the
rows `176`, `177`, `178`, `179`, `180`. -/
theorem fourth0178 :
    fourthInner entries0176 entries0177 entries0178 entries0179 entries0180 = true := by
  cega

/-- The tests of the fourth differences of the row `179` pass on the stored numbers of the
rows `177`, `178`, `179`, `180`, `181`. -/
theorem fourth0179 :
    fourthInner entries0177 entries0178 entries0179 entries0180 entries0181 = true := by
  cega

/-- The tests of the fourth differences of the row `180` pass on the stored numbers of the
rows `178`, `179`, `180`, `181`, `182`. -/
theorem fourth0180 :
    fourthInner entries0178 entries0179 entries0180 entries0181 entries0182 = true := by
  cega

/-- The tests of the fourth differences of the row `181` pass on the stored numbers of the
rows `179`, `180`, `181`, `182`, `183`. -/
theorem fourth0181 :
    fourthInner entries0179 entries0180 entries0181 entries0182 entries0183 = true := by
  cega

/-- The tests of the fourth differences of the row `182` pass on the stored numbers of the
rows `180`, `181`, `182`, `183`, `184`. -/
theorem fourth0182 :
    fourthInner entries0180 entries0181 entries0182 entries0183 entries0184 = true := by
  cega

/-- The tests of the fourth differences of the row `183` pass on the stored numbers of the
rows `181`, `182`, `183`, `184`, `185`. -/
theorem fourth0183 :
    fourthInner entries0181 entries0182 entries0183 entries0184 entries0185 = true := by
  cega

/-- The test `fourthTest j` passes for `176 ≤ j ≤ 183`. -/
theorem fourth022_spec (j : ℕ) (ha : 176 ≤ j) (hb : j ≤ 183) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0174_eq entries0175_eq entries0176_eq entries0177_eq entries0178_eq
      fourth0176
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0175_eq entries0176_eq entries0177_eq entries0178_eq entries0179_eq
      fourth0177
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0176_eq entries0177_eq entries0178_eq entries0179_eq entries0180_eq
      fourth0178
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0177_eq entries0178_eq entries0179_eq entries0180_eq entries0181_eq
      fourth0179
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0178_eq entries0179_eq entries0180_eq entries0181_eq entries0182_eq
      fourth0180
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0179_eq entries0180_eq entries0181_eq entries0182_eq entries0183_eq
      fourth0181
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0180_eq entries0181_eq entries0182_eq entries0183_eq entries0184_eq
      fourth0182
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0181_eq entries0182_eq entries0183_eq entries0184_eq entries0185_eq
      fourth0183

end NavierStokes.Nonuniqueness.Exact.November.Strain
