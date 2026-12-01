/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries031
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries032
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries033
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth024

/-!
# The rows 256 to 263 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `256` to `263` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0256` to `fourth0263` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth032_spec` (one example): `fourthTest j` passes for the rows `256` to `263`.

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

/-- The tests of the fourth differences of the row `256` pass on the stored numbers of the
rows `254`, `255`, `256`, `257`, `258`. -/
theorem fourth0256 :
    fourthInner entries0254 entries0255 entries0256 entries0257 entries0258 = true := by
  cega

/-- The tests of the fourth differences of the row `257` pass on the stored numbers of the
rows `255`, `256`, `257`, `258`, `259`. -/
theorem fourth0257 :
    fourthInner entries0255 entries0256 entries0257 entries0258 entries0259 = true := by
  cega

/-- The tests of the fourth differences of the row `258` pass on the stored numbers of the
rows `256`, `257`, `258`, `259`, `260`. -/
theorem fourth0258 :
    fourthInner entries0256 entries0257 entries0258 entries0259 entries0260 = true := by
  cega

/-- The tests of the fourth differences of the row `259` pass on the stored numbers of the
rows `257`, `258`, `259`, `260`, `261`. -/
theorem fourth0259 :
    fourthInner entries0257 entries0258 entries0259 entries0260 entries0261 = true := by
  cega

/-- The tests of the fourth differences of the row `260` pass on the stored numbers of the
rows `258`, `259`, `260`, `261`, `262`. -/
theorem fourth0260 :
    fourthInner entries0258 entries0259 entries0260 entries0261 entries0262 = true := by
  cega

/-- The tests of the fourth differences of the row `261` pass on the stored numbers of the
rows `259`, `260`, `261`, `262`, `263`. -/
theorem fourth0261 :
    fourthInner entries0259 entries0260 entries0261 entries0262 entries0263 = true := by
  cega

/-- The tests of the fourth differences of the row `262` pass on the stored numbers of the
rows `260`, `261`, `262`, `263`, `264`. -/
theorem fourth0262 :
    fourthInner entries0260 entries0261 entries0262 entries0263 entries0264 = true := by
  cega

/-- The tests of the fourth differences of the row `263` pass on the stored numbers of the
rows `261`, `262`, `263`, `264`, `265`. -/
theorem fourth0263 :
    fourthInner entries0261 entries0262 entries0263 entries0264 entries0265 = true := by
  cega

/-- The test `fourthTest j` passes for `256 ≤ j ≤ 263`. -/
theorem fourth032_spec (j : ℕ) (ha : 256 ≤ j) (hb : j ≤ 263) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0254_eq entries0255_eq entries0256_eq entries0257_eq entries0258_eq
      fourth0256
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0255_eq entries0256_eq entries0257_eq entries0258_eq entries0259_eq
      fourth0257
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0256_eq entries0257_eq entries0258_eq entries0259_eq entries0260_eq
      fourth0258
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0257_eq entries0258_eq entries0259_eq entries0260_eq entries0261_eq
      fourth0259
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0258_eq entries0259_eq entries0260_eq entries0261_eq entries0262_eq
      fourth0260
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0259_eq entries0260_eq entries0261_eq entries0262_eq entries0263_eq
      fourth0261
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0260_eq entries0261_eq entries0262_eq entries0263_eq entries0264_eq
      fourth0262
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0261_eq entries0262_eq entries0263_eq entries0264_eq entries0265_eq
      fourth0263

end NavierStokes.Nonuniqueness.Exact.November.Strain
