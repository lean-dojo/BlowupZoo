/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries172
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries173
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries174
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth165

/-!
# The rows 1384 to 1391 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1384` to `1391` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1384` to `fourth1391` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth173_spec` (one example): `fourthTest j` passes for the rows `1384` to `1391`.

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

/-- The tests of the fourth differences of the row `1384` pass on the stored numbers of the
rows `1382`, `1383`, `1384`, `1385`, `1386`. -/
theorem fourth1384 :
    fourthInner entries1382 entries1383 entries1384 entries1385 entries1386 = true := by
  cega

/-- The tests of the fourth differences of the row `1385` pass on the stored numbers of the
rows `1383`, `1384`, `1385`, `1386`, `1387`. -/
theorem fourth1385 :
    fourthInner entries1383 entries1384 entries1385 entries1386 entries1387 = true := by
  cega

/-- The tests of the fourth differences of the row `1386` pass on the stored numbers of the
rows `1384`, `1385`, `1386`, `1387`, `1388`. -/
theorem fourth1386 :
    fourthInner entries1384 entries1385 entries1386 entries1387 entries1388 = true := by
  cega

/-- The tests of the fourth differences of the row `1387` pass on the stored numbers of the
rows `1385`, `1386`, `1387`, `1388`, `1389`. -/
theorem fourth1387 :
    fourthInner entries1385 entries1386 entries1387 entries1388 entries1389 = true := by
  cega

/-- The tests of the fourth differences of the row `1388` pass on the stored numbers of the
rows `1386`, `1387`, `1388`, `1389`, `1390`. -/
theorem fourth1388 :
    fourthInner entries1386 entries1387 entries1388 entries1389 entries1390 = true := by
  cega

/-- The tests of the fourth differences of the row `1389` pass on the stored numbers of the
rows `1387`, `1388`, `1389`, `1390`, `1391`. -/
theorem fourth1389 :
    fourthInner entries1387 entries1388 entries1389 entries1390 entries1391 = true := by
  cega

/-- The tests of the fourth differences of the row `1390` pass on the stored numbers of the
rows `1388`, `1389`, `1390`, `1391`, `1392`. -/
theorem fourth1390 :
    fourthInner entries1388 entries1389 entries1390 entries1391 entries1392 = true := by
  cega

/-- The tests of the fourth differences of the row `1391` pass on the stored numbers of the
rows `1389`, `1390`, `1391`, `1392`, `1393`. -/
theorem fourth1391 :
    fourthInner entries1389 entries1390 entries1391 entries1392 entries1393 = true := by
  cega

/-- The test `fourthTest j` passes for `1384 ≤ j ≤ 1391`. -/
theorem fourth173_spec (j : ℕ) (ha : 1384 ≤ j) (hb : j ≤ 1391) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1382_eq entries1383_eq entries1384_eq entries1385_eq entries1386_eq
      fourth1384
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1383_eq entries1384_eq entries1385_eq entries1386_eq entries1387_eq
      fourth1385
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1384_eq entries1385_eq entries1386_eq entries1387_eq entries1388_eq
      fourth1386
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1385_eq entries1386_eq entries1387_eq entries1388_eq entries1389_eq
      fourth1387
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1386_eq entries1387_eq entries1388_eq entries1389_eq entries1390_eq
      fourth1388
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1387_eq entries1388_eq entries1389_eq entries1390_eq entries1391_eq
      fourth1389
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1388_eq entries1389_eq entries1390_eq entries1391_eq entries1392_eq
      fourth1390
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1389_eq entries1390_eq entries1391_eq entries1392_eq entries1393_eq
      fourth1391

end NavierStokes.Nonuniqueness.Exact.November.Strain
