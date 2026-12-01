/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries156
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries157
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries158
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth149

/-!
# The rows 1256 to 1263 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1256` to `1263` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1256` to `fourth1263` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth157_spec` (one example): `fourthTest j` passes for the rows `1256` to `1263`.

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

/-- The tests of the fourth differences of the row `1256` pass on the stored numbers of the
rows `1254`, `1255`, `1256`, `1257`, `1258`. -/
theorem fourth1256 :
    fourthInner entries1254 entries1255 entries1256 entries1257 entries1258 = true := by
  cega

/-- The tests of the fourth differences of the row `1257` pass on the stored numbers of the
rows `1255`, `1256`, `1257`, `1258`, `1259`. -/
theorem fourth1257 :
    fourthInner entries1255 entries1256 entries1257 entries1258 entries1259 = true := by
  cega

/-- The tests of the fourth differences of the row `1258` pass on the stored numbers of the
rows `1256`, `1257`, `1258`, `1259`, `1260`. -/
theorem fourth1258 :
    fourthInner entries1256 entries1257 entries1258 entries1259 entries1260 = true := by
  cega

/-- The tests of the fourth differences of the row `1259` pass on the stored numbers of the
rows `1257`, `1258`, `1259`, `1260`, `1261`. -/
theorem fourth1259 :
    fourthInner entries1257 entries1258 entries1259 entries1260 entries1261 = true := by
  cega

/-- The tests of the fourth differences of the row `1260` pass on the stored numbers of the
rows `1258`, `1259`, `1260`, `1261`, `1262`. -/
theorem fourth1260 :
    fourthInner entries1258 entries1259 entries1260 entries1261 entries1262 = true := by
  cega

/-- The tests of the fourth differences of the row `1261` pass on the stored numbers of the
rows `1259`, `1260`, `1261`, `1262`, `1263`. -/
theorem fourth1261 :
    fourthInner entries1259 entries1260 entries1261 entries1262 entries1263 = true := by
  cega

/-- The tests of the fourth differences of the row `1262` pass on the stored numbers of the
rows `1260`, `1261`, `1262`, `1263`, `1264`. -/
theorem fourth1262 :
    fourthInner entries1260 entries1261 entries1262 entries1263 entries1264 = true := by
  cega

/-- The tests of the fourth differences of the row `1263` pass on the stored numbers of the
rows `1261`, `1262`, `1263`, `1264`, `1265`. -/
theorem fourth1263 :
    fourthInner entries1261 entries1262 entries1263 entries1264 entries1265 = true := by
  cega

/-- The test `fourthTest j` passes for `1256 ≤ j ≤ 1263`. -/
theorem fourth157_spec (j : ℕ) (ha : 1256 ≤ j) (hb : j ≤ 1263) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1254_eq entries1255_eq entries1256_eq entries1257_eq entries1258_eq
      fourth1256
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1255_eq entries1256_eq entries1257_eq entries1258_eq entries1259_eq
      fourth1257
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1256_eq entries1257_eq entries1258_eq entries1259_eq entries1260_eq
      fourth1258
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1257_eq entries1258_eq entries1259_eq entries1260_eq entries1261_eq
      fourth1259
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1258_eq entries1259_eq entries1260_eq entries1261_eq entries1262_eq
      fourth1260
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1259_eq entries1260_eq entries1261_eq entries1262_eq entries1263_eq
      fourth1261
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1260_eq entries1261_eq entries1262_eq entries1263_eq entries1264_eq
      fourth1262
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1261_eq entries1262_eq entries1263_eq entries1264_eq entries1265_eq
      fourth1263

end NavierStokes.Nonuniqueness.Exact.November.Strain
