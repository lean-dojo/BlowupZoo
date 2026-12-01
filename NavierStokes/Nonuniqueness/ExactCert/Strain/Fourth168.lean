/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries167
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries168
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries169
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth160

/-!
# The rows 1344 to 1351 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1344` to `1351` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1344` to `fourth1351` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth168_spec` (one example): `fourthTest j` passes for the rows `1344` to `1351`.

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

/-- The tests of the fourth differences of the row `1344` pass on the stored numbers of the
rows `1342`, `1343`, `1344`, `1345`, `1346`. -/
theorem fourth1344 :
    fourthInner entries1342 entries1343 entries1344 entries1345 entries1346 = true := by
  cega

/-- The tests of the fourth differences of the row `1345` pass on the stored numbers of the
rows `1343`, `1344`, `1345`, `1346`, `1347`. -/
theorem fourth1345 :
    fourthInner entries1343 entries1344 entries1345 entries1346 entries1347 = true := by
  cega

/-- The tests of the fourth differences of the row `1346` pass on the stored numbers of the
rows `1344`, `1345`, `1346`, `1347`, `1348`. -/
theorem fourth1346 :
    fourthInner entries1344 entries1345 entries1346 entries1347 entries1348 = true := by
  cega

/-- The tests of the fourth differences of the row `1347` pass on the stored numbers of the
rows `1345`, `1346`, `1347`, `1348`, `1349`. -/
theorem fourth1347 :
    fourthInner entries1345 entries1346 entries1347 entries1348 entries1349 = true := by
  cega

/-- The tests of the fourth differences of the row `1348` pass on the stored numbers of the
rows `1346`, `1347`, `1348`, `1349`, `1350`. -/
theorem fourth1348 :
    fourthInner entries1346 entries1347 entries1348 entries1349 entries1350 = true := by
  cega

/-- The tests of the fourth differences of the row `1349` pass on the stored numbers of the
rows `1347`, `1348`, `1349`, `1350`, `1351`. -/
theorem fourth1349 :
    fourthInner entries1347 entries1348 entries1349 entries1350 entries1351 = true := by
  cega

/-- The tests of the fourth differences of the row `1350` pass on the stored numbers of the
rows `1348`, `1349`, `1350`, `1351`, `1352`. -/
theorem fourth1350 :
    fourthInner entries1348 entries1349 entries1350 entries1351 entries1352 = true := by
  cega

/-- The tests of the fourth differences of the row `1351` pass on the stored numbers of the
rows `1349`, `1350`, `1351`, `1352`, `1353`. -/
theorem fourth1351 :
    fourthInner entries1349 entries1350 entries1351 entries1352 entries1353 = true := by
  cega

/-- The test `fourthTest j` passes for `1344 ≤ j ≤ 1351`. -/
theorem fourth168_spec (j : ℕ) (ha : 1344 ≤ j) (hb : j ≤ 1351) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1342_eq entries1343_eq entries1344_eq entries1345_eq entries1346_eq
      fourth1344
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1343_eq entries1344_eq entries1345_eq entries1346_eq entries1347_eq
      fourth1345
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1344_eq entries1345_eq entries1346_eq entries1347_eq entries1348_eq
      fourth1346
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1345_eq entries1346_eq entries1347_eq entries1348_eq entries1349_eq
      fourth1347
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1346_eq entries1347_eq entries1348_eq entries1349_eq entries1350_eq
      fourth1348
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1347_eq entries1348_eq entries1349_eq entries1350_eq entries1351_eq
      fourth1349
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1348_eq entries1349_eq entries1350_eq entries1351_eq entries1352_eq
      fourth1350
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1349_eq entries1350_eq entries1351_eq entries1352_eq entries1353_eq
      fourth1351

end NavierStokes.Nonuniqueness.Exact.November.Strain
