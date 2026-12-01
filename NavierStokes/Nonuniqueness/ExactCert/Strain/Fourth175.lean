/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries174
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries175
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries176
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth167

/-!
# The rows 1400 to 1407 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1400` to `1407` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1400` to `fourth1407` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth175_spec` (one example): `fourthTest j` passes for the rows `1400` to `1407`.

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

/-- The tests of the fourth differences of the row `1400` pass on the stored numbers of the
rows `1398`, `1399`, `1400`, `1401`, `1402`. -/
theorem fourth1400 :
    fourthInner entries1398 entries1399 entries1400 entries1401 entries1402 = true := by
  cega

/-- The tests of the fourth differences of the row `1401` pass on the stored numbers of the
rows `1399`, `1400`, `1401`, `1402`, `1403`. -/
theorem fourth1401 :
    fourthInner entries1399 entries1400 entries1401 entries1402 entries1403 = true := by
  cega

/-- The tests of the fourth differences of the row `1402` pass on the stored numbers of the
rows `1400`, `1401`, `1402`, `1403`, `1404`. -/
theorem fourth1402 :
    fourthInner entries1400 entries1401 entries1402 entries1403 entries1404 = true := by
  cega

/-- The tests of the fourth differences of the row `1403` pass on the stored numbers of the
rows `1401`, `1402`, `1403`, `1404`, `1405`. -/
theorem fourth1403 :
    fourthInner entries1401 entries1402 entries1403 entries1404 entries1405 = true := by
  cega

/-- The tests of the fourth differences of the row `1404` pass on the stored numbers of the
rows `1402`, `1403`, `1404`, `1405`, `1406`. -/
theorem fourth1404 :
    fourthInner entries1402 entries1403 entries1404 entries1405 entries1406 = true := by
  cega

/-- The tests of the fourth differences of the row `1405` pass on the stored numbers of the
rows `1403`, `1404`, `1405`, `1406`, `1407`. -/
theorem fourth1405 :
    fourthInner entries1403 entries1404 entries1405 entries1406 entries1407 = true := by
  cega

/-- The tests of the fourth differences of the row `1406` pass on the stored numbers of the
rows `1404`, `1405`, `1406`, `1407`, `1408`. -/
theorem fourth1406 :
    fourthInner entries1404 entries1405 entries1406 entries1407 entries1408 = true := by
  cega

/-- The tests of the fourth differences of the row `1407` pass on the stored numbers of the
rows `1405`, `1406`, `1407`, `1408`, `1409`. -/
theorem fourth1407 :
    fourthInner entries1405 entries1406 entries1407 entries1408 entries1409 = true := by
  cega

/-- The test `fourthTest j` passes for `1400 ≤ j ≤ 1407`. -/
theorem fourth175_spec (j : ℕ) (ha : 1400 ≤ j) (hb : j ≤ 1407) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1398_eq entries1399_eq entries1400_eq entries1401_eq entries1402_eq
      fourth1400
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1399_eq entries1400_eq entries1401_eq entries1402_eq entries1403_eq
      fourth1401
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1400_eq entries1401_eq entries1402_eq entries1403_eq entries1404_eq
      fourth1402
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1401_eq entries1402_eq entries1403_eq entries1404_eq entries1405_eq
      fourth1403
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1402_eq entries1403_eq entries1404_eq entries1405_eq entries1406_eq
      fourth1404
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1403_eq entries1404_eq entries1405_eq entries1406_eq entries1407_eq
      fourth1405
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1404_eq entries1405_eq entries1406_eq entries1407_eq entries1408_eq
      fourth1406
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1405_eq entries1406_eq entries1407_eq entries1408_eq entries1409_eq
      fourth1407

end NavierStokes.Nonuniqueness.Exact.November.Strain
