/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries165
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries166
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries167
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth158

/-!
# The rows 1328 to 1335 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1328` to `1335` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1328` to `fourth1335` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth166_spec` (one example): `fourthTest j` passes for the rows `1328` to `1335`.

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

/-- The tests of the fourth differences of the row `1328` pass on the stored numbers of the
rows `1326`, `1327`, `1328`, `1329`, `1330`. -/
theorem fourth1328 :
    fourthInner entries1326 entries1327 entries1328 entries1329 entries1330 = true := by
  cega

/-- The tests of the fourth differences of the row `1329` pass on the stored numbers of the
rows `1327`, `1328`, `1329`, `1330`, `1331`. -/
theorem fourth1329 :
    fourthInner entries1327 entries1328 entries1329 entries1330 entries1331 = true := by
  cega

/-- The tests of the fourth differences of the row `1330` pass on the stored numbers of the
rows `1328`, `1329`, `1330`, `1331`, `1332`. -/
theorem fourth1330 :
    fourthInner entries1328 entries1329 entries1330 entries1331 entries1332 = true := by
  cega

/-- The tests of the fourth differences of the row `1331` pass on the stored numbers of the
rows `1329`, `1330`, `1331`, `1332`, `1333`. -/
theorem fourth1331 :
    fourthInner entries1329 entries1330 entries1331 entries1332 entries1333 = true := by
  cega

/-- The tests of the fourth differences of the row `1332` pass on the stored numbers of the
rows `1330`, `1331`, `1332`, `1333`, `1334`. -/
theorem fourth1332 :
    fourthInner entries1330 entries1331 entries1332 entries1333 entries1334 = true := by
  cega

/-- The tests of the fourth differences of the row `1333` pass on the stored numbers of the
rows `1331`, `1332`, `1333`, `1334`, `1335`. -/
theorem fourth1333 :
    fourthInner entries1331 entries1332 entries1333 entries1334 entries1335 = true := by
  cega

/-- The tests of the fourth differences of the row `1334` pass on the stored numbers of the
rows `1332`, `1333`, `1334`, `1335`, `1336`. -/
theorem fourth1334 :
    fourthInner entries1332 entries1333 entries1334 entries1335 entries1336 = true := by
  cega

/-- The tests of the fourth differences of the row `1335` pass on the stored numbers of the
rows `1333`, `1334`, `1335`, `1336`, `1337`. -/
theorem fourth1335 :
    fourthInner entries1333 entries1334 entries1335 entries1336 entries1337 = true := by
  cega

/-- The test `fourthTest j` passes for `1328 ≤ j ≤ 1335`. -/
theorem fourth166_spec (j : ℕ) (ha : 1328 ≤ j) (hb : j ≤ 1335) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1326_eq entries1327_eq entries1328_eq entries1329_eq entries1330_eq
      fourth1328
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1327_eq entries1328_eq entries1329_eq entries1330_eq entries1331_eq
      fourth1329
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1328_eq entries1329_eq entries1330_eq entries1331_eq entries1332_eq
      fourth1330
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1329_eq entries1330_eq entries1331_eq entries1332_eq entries1333_eq
      fourth1331
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1330_eq entries1331_eq entries1332_eq entries1333_eq entries1334_eq
      fourth1332
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1331_eq entries1332_eq entries1333_eq entries1334_eq entries1335_eq
      fourth1333
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1332_eq entries1333_eq entries1334_eq entries1335_eq entries1336_eq
      fourth1334
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1333_eq entries1334_eq entries1335_eq entries1336_eq entries1337_eq
      fourth1335

end NavierStokes.Nonuniqueness.Exact.November.Strain
