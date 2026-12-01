/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries035
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries036
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries037
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth028

/-!
# The rows 288 to 295 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `288` to `295` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0288` to `fourth0295` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth036_spec` (one example): `fourthTest j` passes for the rows `288` to `295`.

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

/-- The tests of the fourth differences of the row `288` pass on the stored numbers of the
rows `286`, `287`, `288`, `289`, `290`. -/
theorem fourth0288 :
    fourthInner entries0286 entries0287 entries0288 entries0289 entries0290 = true := by
  cega

/-- The tests of the fourth differences of the row `289` pass on the stored numbers of the
rows `287`, `288`, `289`, `290`, `291`. -/
theorem fourth0289 :
    fourthInner entries0287 entries0288 entries0289 entries0290 entries0291 = true := by
  cega

/-- The tests of the fourth differences of the row `290` pass on the stored numbers of the
rows `288`, `289`, `290`, `291`, `292`. -/
theorem fourth0290 :
    fourthInner entries0288 entries0289 entries0290 entries0291 entries0292 = true := by
  cega

/-- The tests of the fourth differences of the row `291` pass on the stored numbers of the
rows `289`, `290`, `291`, `292`, `293`. -/
theorem fourth0291 :
    fourthInner entries0289 entries0290 entries0291 entries0292 entries0293 = true := by
  cega

/-- The tests of the fourth differences of the row `292` pass on the stored numbers of the
rows `290`, `291`, `292`, `293`, `294`. -/
theorem fourth0292 :
    fourthInner entries0290 entries0291 entries0292 entries0293 entries0294 = true := by
  cega

/-- The tests of the fourth differences of the row `293` pass on the stored numbers of the
rows `291`, `292`, `293`, `294`, `295`. -/
theorem fourth0293 :
    fourthInner entries0291 entries0292 entries0293 entries0294 entries0295 = true := by
  cega

/-- The tests of the fourth differences of the row `294` pass on the stored numbers of the
rows `292`, `293`, `294`, `295`, `296`. -/
theorem fourth0294 :
    fourthInner entries0292 entries0293 entries0294 entries0295 entries0296 = true := by
  cega

/-- The tests of the fourth differences of the row `295` pass on the stored numbers of the
rows `293`, `294`, `295`, `296`, `297`. -/
theorem fourth0295 :
    fourthInner entries0293 entries0294 entries0295 entries0296 entries0297 = true := by
  cega

/-- The test `fourthTest j` passes for `288 ≤ j ≤ 295`. -/
theorem fourth036_spec (j : ℕ) (ha : 288 ≤ j) (hb : j ≤ 295) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0286_eq entries0287_eq entries0288_eq entries0289_eq entries0290_eq
      fourth0288
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0287_eq entries0288_eq entries0289_eq entries0290_eq entries0291_eq
      fourth0289
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0288_eq entries0289_eq entries0290_eq entries0291_eq entries0292_eq
      fourth0290
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0289_eq entries0290_eq entries0291_eq entries0292_eq entries0293_eq
      fourth0291
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0290_eq entries0291_eq entries0292_eq entries0293_eq entries0294_eq
      fourth0292
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0291_eq entries0292_eq entries0293_eq entries0294_eq entries0295_eq
      fourth0293
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0292_eq entries0293_eq entries0294_eq entries0295_eq entries0296_eq
      fourth0294
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0293_eq entries0294_eq entries0295_eq entries0296_eq entries0297_eq
      fourth0295

end NavierStokes.Nonuniqueness.Exact.November.Strain
