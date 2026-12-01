/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries155
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries156
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries157
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth148

/-!
# The rows 1248 to 1255 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1248` to `1255` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1248` to `fourth1255` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth156_spec` (one example): `fourthTest j` passes for the rows `1248` to `1255`.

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

/-- The tests of the fourth differences of the row `1248` pass on the stored numbers of the
rows `1246`, `1247`, `1248`, `1249`, `1250`. -/
theorem fourth1248 :
    fourthInner entries1246 entries1247 entries1248 entries1249 entries1250 = true := by
  cega

/-- The tests of the fourth differences of the row `1249` pass on the stored numbers of the
rows `1247`, `1248`, `1249`, `1250`, `1251`. -/
theorem fourth1249 :
    fourthInner entries1247 entries1248 entries1249 entries1250 entries1251 = true := by
  cega

/-- The tests of the fourth differences of the row `1250` pass on the stored numbers of the
rows `1248`, `1249`, `1250`, `1251`, `1252`. -/
theorem fourth1250 :
    fourthInner entries1248 entries1249 entries1250 entries1251 entries1252 = true := by
  cega

/-- The tests of the fourth differences of the row `1251` pass on the stored numbers of the
rows `1249`, `1250`, `1251`, `1252`, `1253`. -/
theorem fourth1251 :
    fourthInner entries1249 entries1250 entries1251 entries1252 entries1253 = true := by
  cega

/-- The tests of the fourth differences of the row `1252` pass on the stored numbers of the
rows `1250`, `1251`, `1252`, `1253`, `1254`. -/
theorem fourth1252 :
    fourthInner entries1250 entries1251 entries1252 entries1253 entries1254 = true := by
  cega

/-- The tests of the fourth differences of the row `1253` pass on the stored numbers of the
rows `1251`, `1252`, `1253`, `1254`, `1255`. -/
theorem fourth1253 :
    fourthInner entries1251 entries1252 entries1253 entries1254 entries1255 = true := by
  cega

/-- The tests of the fourth differences of the row `1254` pass on the stored numbers of the
rows `1252`, `1253`, `1254`, `1255`, `1256`. -/
theorem fourth1254 :
    fourthInner entries1252 entries1253 entries1254 entries1255 entries1256 = true := by
  cega

/-- The tests of the fourth differences of the row `1255` pass on the stored numbers of the
rows `1253`, `1254`, `1255`, `1256`, `1257`. -/
theorem fourth1255 :
    fourthInner entries1253 entries1254 entries1255 entries1256 entries1257 = true := by
  cega

/-- The test `fourthTest j` passes for `1248 ≤ j ≤ 1255`. -/
theorem fourth156_spec (j : ℕ) (ha : 1248 ≤ j) (hb : j ≤ 1255) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1246_eq entries1247_eq entries1248_eq entries1249_eq entries1250_eq
      fourth1248
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1247_eq entries1248_eq entries1249_eq entries1250_eq entries1251_eq
      fourth1249
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1248_eq entries1249_eq entries1250_eq entries1251_eq entries1252_eq
      fourth1250
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1249_eq entries1250_eq entries1251_eq entries1252_eq entries1253_eq
      fourth1251
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1250_eq entries1251_eq entries1252_eq entries1253_eq entries1254_eq
      fourth1252
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1251_eq entries1252_eq entries1253_eq entries1254_eq entries1255_eq
      fourth1253
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1252_eq entries1253_eq entries1254_eq entries1255_eq entries1256_eq
      fourth1254
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1253_eq entries1254_eq entries1255_eq entries1256_eq entries1257_eq
      fourth1255

end NavierStokes.Nonuniqueness.Exact.November.Strain
