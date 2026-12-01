/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries029
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries030
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries031
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth022

/-!
# The rows 240 to 247 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `240` to `247` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0240` to `fourth0247` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth030_spec` (one example): `fourthTest j` passes for the rows `240` to `247`.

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

/-- The tests of the fourth differences of the row `240` pass on the stored numbers of the
rows `238`, `239`, `240`, `241`, `242`. -/
theorem fourth0240 :
    fourthInner entries0238 entries0239 entries0240 entries0241 entries0242 = true := by
  cega

/-- The tests of the fourth differences of the row `241` pass on the stored numbers of the
rows `239`, `240`, `241`, `242`, `243`. -/
theorem fourth0241 :
    fourthInner entries0239 entries0240 entries0241 entries0242 entries0243 = true := by
  cega

/-- The tests of the fourth differences of the row `242` pass on the stored numbers of the
rows `240`, `241`, `242`, `243`, `244`. -/
theorem fourth0242 :
    fourthInner entries0240 entries0241 entries0242 entries0243 entries0244 = true := by
  cega

/-- The tests of the fourth differences of the row `243` pass on the stored numbers of the
rows `241`, `242`, `243`, `244`, `245`. -/
theorem fourth0243 :
    fourthInner entries0241 entries0242 entries0243 entries0244 entries0245 = true := by
  cega

/-- The tests of the fourth differences of the row `244` pass on the stored numbers of the
rows `242`, `243`, `244`, `245`, `246`. -/
theorem fourth0244 :
    fourthInner entries0242 entries0243 entries0244 entries0245 entries0246 = true := by
  cega

/-- The tests of the fourth differences of the row `245` pass on the stored numbers of the
rows `243`, `244`, `245`, `246`, `247`. -/
theorem fourth0245 :
    fourthInner entries0243 entries0244 entries0245 entries0246 entries0247 = true := by
  cega

/-- The tests of the fourth differences of the row `246` pass on the stored numbers of the
rows `244`, `245`, `246`, `247`, `248`. -/
theorem fourth0246 :
    fourthInner entries0244 entries0245 entries0246 entries0247 entries0248 = true := by
  cega

/-- The tests of the fourth differences of the row `247` pass on the stored numbers of the
rows `245`, `246`, `247`, `248`, `249`. -/
theorem fourth0247 :
    fourthInner entries0245 entries0246 entries0247 entries0248 entries0249 = true := by
  cega

/-- The test `fourthTest j` passes for `240 ≤ j ≤ 247`. -/
theorem fourth030_spec (j : ℕ) (ha : 240 ≤ j) (hb : j ≤ 247) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0238_eq entries0239_eq entries0240_eq entries0241_eq entries0242_eq
      fourth0240
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0239_eq entries0240_eq entries0241_eq entries0242_eq entries0243_eq
      fourth0241
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0240_eq entries0241_eq entries0242_eq entries0243_eq entries0244_eq
      fourth0242
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0241_eq entries0242_eq entries0243_eq entries0244_eq entries0245_eq
      fourth0243
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0242_eq entries0243_eq entries0244_eq entries0245_eq entries0246_eq
      fourth0244
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0243_eq entries0244_eq entries0245_eq entries0246_eq entries0247_eq
      fourth0245
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0244_eq entries0245_eq entries0246_eq entries0247_eq entries0248_eq
      fourth0246
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0245_eq entries0246_eq entries0247_eq entries0248_eq entries0249_eq
      fourth0247

end NavierStokes.Nonuniqueness.Exact.November.Strain
