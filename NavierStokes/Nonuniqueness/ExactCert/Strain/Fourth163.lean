/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries162
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries163
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries164
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth155

/-!
# The rows 1304 to 1311 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1304` to `1311` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1304` to `fourth1311` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth163_spec` (one example): `fourthTest j` passes for the rows `1304` to `1311`.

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

/-- The tests of the fourth differences of the row `1304` pass on the stored numbers of the
rows `1302`, `1303`, `1304`, `1305`, `1306`. -/
theorem fourth1304 :
    fourthInner entries1302 entries1303 entries1304 entries1305 entries1306 = true := by
  cega

/-- The tests of the fourth differences of the row `1305` pass on the stored numbers of the
rows `1303`, `1304`, `1305`, `1306`, `1307`. -/
theorem fourth1305 :
    fourthInner entries1303 entries1304 entries1305 entries1306 entries1307 = true := by
  cega

/-- The tests of the fourth differences of the row `1306` pass on the stored numbers of the
rows `1304`, `1305`, `1306`, `1307`, `1308`. -/
theorem fourth1306 :
    fourthInner entries1304 entries1305 entries1306 entries1307 entries1308 = true := by
  cega

/-- The tests of the fourth differences of the row `1307` pass on the stored numbers of the
rows `1305`, `1306`, `1307`, `1308`, `1309`. -/
theorem fourth1307 :
    fourthInner entries1305 entries1306 entries1307 entries1308 entries1309 = true := by
  cega

/-- The tests of the fourth differences of the row `1308` pass on the stored numbers of the
rows `1306`, `1307`, `1308`, `1309`, `1310`. -/
theorem fourth1308 :
    fourthInner entries1306 entries1307 entries1308 entries1309 entries1310 = true := by
  cega

/-- The tests of the fourth differences of the row `1309` pass on the stored numbers of the
rows `1307`, `1308`, `1309`, `1310`, `1311`. -/
theorem fourth1309 :
    fourthInner entries1307 entries1308 entries1309 entries1310 entries1311 = true := by
  cega

/-- The tests of the fourth differences of the row `1310` pass on the stored numbers of the
rows `1308`, `1309`, `1310`, `1311`, `1312`. -/
theorem fourth1310 :
    fourthInner entries1308 entries1309 entries1310 entries1311 entries1312 = true := by
  cega

/-- The tests of the fourth differences of the row `1311` pass on the stored numbers of the
rows `1309`, `1310`, `1311`, `1312`, `1313`. -/
theorem fourth1311 :
    fourthInner entries1309 entries1310 entries1311 entries1312 entries1313 = true := by
  cega

/-- The test `fourthTest j` passes for `1304 ≤ j ≤ 1311`. -/
theorem fourth163_spec (j : ℕ) (ha : 1304 ≤ j) (hb : j ≤ 1311) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1302_eq entries1303_eq entries1304_eq entries1305_eq entries1306_eq
      fourth1304
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1303_eq entries1304_eq entries1305_eq entries1306_eq entries1307_eq
      fourth1305
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1304_eq entries1305_eq entries1306_eq entries1307_eq entries1308_eq
      fourth1306
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1305_eq entries1306_eq entries1307_eq entries1308_eq entries1309_eq
      fourth1307
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1306_eq entries1307_eq entries1308_eq entries1309_eq entries1310_eq
      fourth1308
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1307_eq entries1308_eq entries1309_eq entries1310_eq entries1311_eq
      fourth1309
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1308_eq entries1309_eq entries1310_eq entries1311_eq entries1312_eq
      fourth1310
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1309_eq entries1310_eq entries1311_eq entries1312_eq entries1313_eq
      fourth1311

end NavierStokes.Nonuniqueness.Exact.November.Strain
