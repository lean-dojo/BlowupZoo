/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries164
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries165
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries166
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth157

/-!
# The rows 1320 to 1327 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1320` to `1327` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1320` to `fourth1327` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth165_spec` (one example): `fourthTest j` passes for the rows `1320` to `1327`.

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

/-- The tests of the fourth differences of the row `1320` pass on the stored numbers of the
rows `1318`, `1319`, `1320`, `1321`, `1322`. -/
theorem fourth1320 :
    fourthInner entries1318 entries1319 entries1320 entries1321 entries1322 = true := by
  cega

/-- The tests of the fourth differences of the row `1321` pass on the stored numbers of the
rows `1319`, `1320`, `1321`, `1322`, `1323`. -/
theorem fourth1321 :
    fourthInner entries1319 entries1320 entries1321 entries1322 entries1323 = true := by
  cega

/-- The tests of the fourth differences of the row `1322` pass on the stored numbers of the
rows `1320`, `1321`, `1322`, `1323`, `1324`. -/
theorem fourth1322 :
    fourthInner entries1320 entries1321 entries1322 entries1323 entries1324 = true := by
  cega

/-- The tests of the fourth differences of the row `1323` pass on the stored numbers of the
rows `1321`, `1322`, `1323`, `1324`, `1325`. -/
theorem fourth1323 :
    fourthInner entries1321 entries1322 entries1323 entries1324 entries1325 = true := by
  cega

/-- The tests of the fourth differences of the row `1324` pass on the stored numbers of the
rows `1322`, `1323`, `1324`, `1325`, `1326`. -/
theorem fourth1324 :
    fourthInner entries1322 entries1323 entries1324 entries1325 entries1326 = true := by
  cega

/-- The tests of the fourth differences of the row `1325` pass on the stored numbers of the
rows `1323`, `1324`, `1325`, `1326`, `1327`. -/
theorem fourth1325 :
    fourthInner entries1323 entries1324 entries1325 entries1326 entries1327 = true := by
  cega

/-- The tests of the fourth differences of the row `1326` pass on the stored numbers of the
rows `1324`, `1325`, `1326`, `1327`, `1328`. -/
theorem fourth1326 :
    fourthInner entries1324 entries1325 entries1326 entries1327 entries1328 = true := by
  cega

/-- The tests of the fourth differences of the row `1327` pass on the stored numbers of the
rows `1325`, `1326`, `1327`, `1328`, `1329`. -/
theorem fourth1327 :
    fourthInner entries1325 entries1326 entries1327 entries1328 entries1329 = true := by
  cega

/-- The test `fourthTest j` passes for `1320 ≤ j ≤ 1327`. -/
theorem fourth165_spec (j : ℕ) (ha : 1320 ≤ j) (hb : j ≤ 1327) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1318_eq entries1319_eq entries1320_eq entries1321_eq entries1322_eq
      fourth1320
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1319_eq entries1320_eq entries1321_eq entries1322_eq entries1323_eq
      fourth1321
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1320_eq entries1321_eq entries1322_eq entries1323_eq entries1324_eq
      fourth1322
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1321_eq entries1322_eq entries1323_eq entries1324_eq entries1325_eq
      fourth1323
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1322_eq entries1323_eq entries1324_eq entries1325_eq entries1326_eq
      fourth1324
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1323_eq entries1324_eq entries1325_eq entries1326_eq entries1327_eq
      fourth1325
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1324_eq entries1325_eq entries1326_eq entries1327_eq entries1328_eq
      fourth1326
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1325_eq entries1326_eq entries1327_eq entries1328_eq entries1329_eq
      fourth1327

end NavierStokes.Nonuniqueness.Exact.November.Strain
