/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries061
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries062
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries063
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth054

/-!
# The rows 496 to 503 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `496` to `503` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0496` to `fourth0503` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth062_spec` (one example): `fourthTest j` passes for the rows `496` to `503`.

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

/-- The tests of the fourth differences of the row `496` pass on the stored numbers of the
rows `494`, `495`, `496`, `497`, `498`. -/
theorem fourth0496 :
    fourthInner entries0494 entries0495 entries0496 entries0497 entries0498 = true := by
  cega

/-- The tests of the fourth differences of the row `497` pass on the stored numbers of the
rows `495`, `496`, `497`, `498`, `499`. -/
theorem fourth0497 :
    fourthInner entries0495 entries0496 entries0497 entries0498 entries0499 = true := by
  cega

/-- The tests of the fourth differences of the row `498` pass on the stored numbers of the
rows `496`, `497`, `498`, `499`, `500`. -/
theorem fourth0498 :
    fourthInner entries0496 entries0497 entries0498 entries0499 entries0500 = true := by
  cega

/-- The tests of the fourth differences of the row `499` pass on the stored numbers of the
rows `497`, `498`, `499`, `500`, `501`. -/
theorem fourth0499 :
    fourthInner entries0497 entries0498 entries0499 entries0500 entries0501 = true := by
  cega

/-- The tests of the fourth differences of the row `500` pass on the stored numbers of the
rows `498`, `499`, `500`, `501`, `502`. -/
theorem fourth0500 :
    fourthInner entries0498 entries0499 entries0500 entries0501 entries0502 = true := by
  cega

/-- The tests of the fourth differences of the row `501` pass on the stored numbers of the
rows `499`, `500`, `501`, `502`, `503`. -/
theorem fourth0501 :
    fourthInner entries0499 entries0500 entries0501 entries0502 entries0503 = true := by
  cega

/-- The tests of the fourth differences of the row `502` pass on the stored numbers of the
rows `500`, `501`, `502`, `503`, `504`. -/
theorem fourth0502 :
    fourthInner entries0500 entries0501 entries0502 entries0503 entries0504 = true := by
  cega

/-- The tests of the fourth differences of the row `503` pass on the stored numbers of the
rows `501`, `502`, `503`, `504`, `505`. -/
theorem fourth0503 :
    fourthInner entries0501 entries0502 entries0503 entries0504 entries0505 = true := by
  cega

/-- The test `fourthTest j` passes for `496 ≤ j ≤ 503`. -/
theorem fourth062_spec (j : ℕ) (ha : 496 ≤ j) (hb : j ≤ 503) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0494_eq entries0495_eq entries0496_eq entries0497_eq entries0498_eq
      fourth0496
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0495_eq entries0496_eq entries0497_eq entries0498_eq entries0499_eq
      fourth0497
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0496_eq entries0497_eq entries0498_eq entries0499_eq entries0500_eq
      fourth0498
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0497_eq entries0498_eq entries0499_eq entries0500_eq entries0501_eq
      fourth0499
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0498_eq entries0499_eq entries0500_eq entries0501_eq entries0502_eq
      fourth0500
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0499_eq entries0500_eq entries0501_eq entries0502_eq entries0503_eq
      fourth0501
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0500_eq entries0501_eq entries0502_eq entries0503_eq entries0504_eq
      fourth0502
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0501_eq entries0502_eq entries0503_eq entries0504_eq entries0505_eq
      fourth0503

end NavierStokes.Nonuniqueness.Exact.November.Strain
