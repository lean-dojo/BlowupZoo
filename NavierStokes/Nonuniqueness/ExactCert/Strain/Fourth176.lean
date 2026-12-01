/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries175
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries176
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth168

/-!
# The rows 1408 to 1410 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1408` to `1410` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1408` to `fourth1410` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth176_spec` (one example): `fourthTest j` passes for the rows `1408` to `1410`.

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

/-- The tests of the fourth differences of the row `1408` pass on the stored numbers of the
rows `1406`, `1407`, `1408`, `1409`, `1410`. -/
theorem fourth1408 :
    fourthInner entries1406 entries1407 entries1408 entries1409 entries1410 = true := by
  cega

/-- The tests of the fourth differences of the row `1409` pass on the stored numbers of the
rows `1407`, `1408`, `1409`, `1410`, `1409`. -/
theorem fourth1409 :
    fourthInner entries1407 entries1408 entries1409 entries1410 entries1409 = true := by
  cega

/-- The tests of the fourth differences of the row `1410` pass on the stored numbers of the
rows `1408`, `1409`, `1410`, `1409`, `1408`. -/
theorem fourth1410 :
    fourthInner entries1408 entries1409 entries1410 entries1409 entries1408 = true := by
  cega

/-- The test `fourthTest j` passes for `1408 ≤ j ≤ 1410`. -/
theorem fourth176_spec (j : ℕ) (ha : 1408 ≤ j) (hb : j ≤ 1410) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1406_eq entries1407_eq entries1408_eq entries1409_eq entries1410_eq
      fourth1408
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1407_eq entries1408_eq entries1409_eq entries1410_eq entries1409_eq
      fourth1409
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1408_eq entries1409_eq entries1410_eq entries1409_eq entries1408_eq
      fourth1410

end NavierStokes.Nonuniqueness.Exact.November.Strain
