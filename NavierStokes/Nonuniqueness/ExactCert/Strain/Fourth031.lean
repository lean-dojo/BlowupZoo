/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries030
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries031
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries032
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth023

/-!
# The rows 248 to 255 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `248` to `255` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0248` to `fourth0255` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth031_spec` (one example): `fourthTest j` passes for the rows `248` to `255`.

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

/-- The tests of the fourth differences of the row `248` pass on the stored numbers of the
rows `246`, `247`, `248`, `249`, `250`. -/
theorem fourth0248 :
    fourthInner entries0246 entries0247 entries0248 entries0249 entries0250 = true := by
  cega

/-- The tests of the fourth differences of the row `249` pass on the stored numbers of the
rows `247`, `248`, `249`, `250`, `251`. -/
theorem fourth0249 :
    fourthInner entries0247 entries0248 entries0249 entries0250 entries0251 = true := by
  cega

/-- The tests of the fourth differences of the row `250` pass on the stored numbers of the
rows `248`, `249`, `250`, `251`, `252`. -/
theorem fourth0250 :
    fourthInner entries0248 entries0249 entries0250 entries0251 entries0252 = true := by
  cega

/-- The tests of the fourth differences of the row `251` pass on the stored numbers of the
rows `249`, `250`, `251`, `252`, `253`. -/
theorem fourth0251 :
    fourthInner entries0249 entries0250 entries0251 entries0252 entries0253 = true := by
  cega

/-- The tests of the fourth differences of the row `252` pass on the stored numbers of the
rows `250`, `251`, `252`, `253`, `254`. -/
theorem fourth0252 :
    fourthInner entries0250 entries0251 entries0252 entries0253 entries0254 = true := by
  cega

/-- The tests of the fourth differences of the row `253` pass on the stored numbers of the
rows `251`, `252`, `253`, `254`, `255`. -/
theorem fourth0253 :
    fourthInner entries0251 entries0252 entries0253 entries0254 entries0255 = true := by
  cega

/-- The tests of the fourth differences of the row `254` pass on the stored numbers of the
rows `252`, `253`, `254`, `255`, `256`. -/
theorem fourth0254 :
    fourthInner entries0252 entries0253 entries0254 entries0255 entries0256 = true := by
  cega

/-- The tests of the fourth differences of the row `255` pass on the stored numbers of the
rows `253`, `254`, `255`, `256`, `257`. -/
theorem fourth0255 :
    fourthInner entries0253 entries0254 entries0255 entries0256 entries0257 = true := by
  cega

/-- The test `fourthTest j` passes for `248 ≤ j ≤ 255`. -/
theorem fourth031_spec (j : ℕ) (ha : 248 ≤ j) (hb : j ≤ 255) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0246_eq entries0247_eq entries0248_eq entries0249_eq entries0250_eq
      fourth0248
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0247_eq entries0248_eq entries0249_eq entries0250_eq entries0251_eq
      fourth0249
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0248_eq entries0249_eq entries0250_eq entries0251_eq entries0252_eq
      fourth0250
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0249_eq entries0250_eq entries0251_eq entries0252_eq entries0253_eq
      fourth0251
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0250_eq entries0251_eq entries0252_eq entries0253_eq entries0254_eq
      fourth0252
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0251_eq entries0252_eq entries0253_eq entries0254_eq entries0255_eq
      fourth0253
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0252_eq entries0253_eq entries0254_eq entries0255_eq entries0256_eq
      fourth0254
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0253_eq entries0254_eq entries0255_eq entries0256_eq entries0257_eq
      fourth0255

end NavierStokes.Nonuniqueness.Exact.November.Strain
