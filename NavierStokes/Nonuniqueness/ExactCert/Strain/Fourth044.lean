/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries043
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries044
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries045
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth036

/-!
# The rows 352 to 359 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `352` to `359` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0352` to `fourth0359` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth044_spec` (one example): `fourthTest j` passes for the rows `352` to `359`.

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

/-- The tests of the fourth differences of the row `352` pass on the stored numbers of the
rows `350`, `351`, `352`, `353`, `354`. -/
theorem fourth0352 :
    fourthInner entries0350 entries0351 entries0352 entries0353 entries0354 = true := by
  cega

/-- The tests of the fourth differences of the row `353` pass on the stored numbers of the
rows `351`, `352`, `353`, `354`, `355`. -/
theorem fourth0353 :
    fourthInner entries0351 entries0352 entries0353 entries0354 entries0355 = true := by
  cega

/-- The tests of the fourth differences of the row `354` pass on the stored numbers of the
rows `352`, `353`, `354`, `355`, `356`. -/
theorem fourth0354 :
    fourthInner entries0352 entries0353 entries0354 entries0355 entries0356 = true := by
  cega

/-- The tests of the fourth differences of the row `355` pass on the stored numbers of the
rows `353`, `354`, `355`, `356`, `357`. -/
theorem fourth0355 :
    fourthInner entries0353 entries0354 entries0355 entries0356 entries0357 = true := by
  cega

/-- The tests of the fourth differences of the row `356` pass on the stored numbers of the
rows `354`, `355`, `356`, `357`, `358`. -/
theorem fourth0356 :
    fourthInner entries0354 entries0355 entries0356 entries0357 entries0358 = true := by
  cega

/-- The tests of the fourth differences of the row `357` pass on the stored numbers of the
rows `355`, `356`, `357`, `358`, `359`. -/
theorem fourth0357 :
    fourthInner entries0355 entries0356 entries0357 entries0358 entries0359 = true := by
  cega

/-- The tests of the fourth differences of the row `358` pass on the stored numbers of the
rows `356`, `357`, `358`, `359`, `360`. -/
theorem fourth0358 :
    fourthInner entries0356 entries0357 entries0358 entries0359 entries0360 = true := by
  cega

/-- The tests of the fourth differences of the row `359` pass on the stored numbers of the
rows `357`, `358`, `359`, `360`, `361`. -/
theorem fourth0359 :
    fourthInner entries0357 entries0358 entries0359 entries0360 entries0361 = true := by
  cega

/-- The test `fourthTest j` passes for `352 ≤ j ≤ 359`. -/
theorem fourth044_spec (j : ℕ) (ha : 352 ≤ j) (hb : j ≤ 359) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0350_eq entries0351_eq entries0352_eq entries0353_eq entries0354_eq
      fourth0352
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0351_eq entries0352_eq entries0353_eq entries0354_eq entries0355_eq
      fourth0353
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0352_eq entries0353_eq entries0354_eq entries0355_eq entries0356_eq
      fourth0354
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0353_eq entries0354_eq entries0355_eq entries0356_eq entries0357_eq
      fourth0355
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0354_eq entries0355_eq entries0356_eq entries0357_eq entries0358_eq
      fourth0356
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0355_eq entries0356_eq entries0357_eq entries0358_eq entries0359_eq
      fourth0357
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0356_eq entries0357_eq entries0358_eq entries0359_eq entries0360_eq
      fourth0358
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0357_eq entries0358_eq entries0359_eq entries0360_eq entries0361_eq
      fourth0359

end NavierStokes.Nonuniqueness.Exact.November.Strain
