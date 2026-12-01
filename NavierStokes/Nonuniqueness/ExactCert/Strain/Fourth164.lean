/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries163
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries164
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries165
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth156

/-!
# The rows 1312 to 1319 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1312` to `1319` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1312` to `fourth1319` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth164_spec` (one example): `fourthTest j` passes for the rows `1312` to `1319`.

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

/-- The tests of the fourth differences of the row `1312` pass on the stored numbers of the
rows `1310`, `1311`, `1312`, `1313`, `1314`. -/
theorem fourth1312 :
    fourthInner entries1310 entries1311 entries1312 entries1313 entries1314 = true := by
  cega

/-- The tests of the fourth differences of the row `1313` pass on the stored numbers of the
rows `1311`, `1312`, `1313`, `1314`, `1315`. -/
theorem fourth1313 :
    fourthInner entries1311 entries1312 entries1313 entries1314 entries1315 = true := by
  cega

/-- The tests of the fourth differences of the row `1314` pass on the stored numbers of the
rows `1312`, `1313`, `1314`, `1315`, `1316`. -/
theorem fourth1314 :
    fourthInner entries1312 entries1313 entries1314 entries1315 entries1316 = true := by
  cega

/-- The tests of the fourth differences of the row `1315` pass on the stored numbers of the
rows `1313`, `1314`, `1315`, `1316`, `1317`. -/
theorem fourth1315 :
    fourthInner entries1313 entries1314 entries1315 entries1316 entries1317 = true := by
  cega

/-- The tests of the fourth differences of the row `1316` pass on the stored numbers of the
rows `1314`, `1315`, `1316`, `1317`, `1318`. -/
theorem fourth1316 :
    fourthInner entries1314 entries1315 entries1316 entries1317 entries1318 = true := by
  cega

/-- The tests of the fourth differences of the row `1317` pass on the stored numbers of the
rows `1315`, `1316`, `1317`, `1318`, `1319`. -/
theorem fourth1317 :
    fourthInner entries1315 entries1316 entries1317 entries1318 entries1319 = true := by
  cega

/-- The tests of the fourth differences of the row `1318` pass on the stored numbers of the
rows `1316`, `1317`, `1318`, `1319`, `1320`. -/
theorem fourth1318 :
    fourthInner entries1316 entries1317 entries1318 entries1319 entries1320 = true := by
  cega

/-- The tests of the fourth differences of the row `1319` pass on the stored numbers of the
rows `1317`, `1318`, `1319`, `1320`, `1321`. -/
theorem fourth1319 :
    fourthInner entries1317 entries1318 entries1319 entries1320 entries1321 = true := by
  cega

/-- The test `fourthTest j` passes for `1312 ≤ j ≤ 1319`. -/
theorem fourth164_spec (j : ℕ) (ha : 1312 ≤ j) (hb : j ≤ 1319) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1310_eq entries1311_eq entries1312_eq entries1313_eq entries1314_eq
      fourth1312
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1311_eq entries1312_eq entries1313_eq entries1314_eq entries1315_eq
      fourth1313
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1312_eq entries1313_eq entries1314_eq entries1315_eq entries1316_eq
      fourth1314
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1313_eq entries1314_eq entries1315_eq entries1316_eq entries1317_eq
      fourth1315
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1314_eq entries1315_eq entries1316_eq entries1317_eq entries1318_eq
      fourth1316
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1315_eq entries1316_eq entries1317_eq entries1318_eq entries1319_eq
      fourth1317
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1316_eq entries1317_eq entries1318_eq entries1319_eq entries1320_eq
      fourth1318
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1317_eq entries1318_eq entries1319_eq entries1320_eq entries1321_eq
      fourth1319

end NavierStokes.Nonuniqueness.Exact.November.Strain
