/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries036
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries037
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries038
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth029

/-!
# The rows 296 to 303 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `296` to `303` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0296` to `fourth0303` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth037_spec` (one example): `fourthTest j` passes for the rows `296` to `303`.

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

/-- The tests of the fourth differences of the row `296` pass on the stored numbers of the
rows `294`, `295`, `296`, `297`, `298`. -/
theorem fourth0296 :
    fourthInner entries0294 entries0295 entries0296 entries0297 entries0298 = true := by
  cega

/-- The tests of the fourth differences of the row `297` pass on the stored numbers of the
rows `295`, `296`, `297`, `298`, `299`. -/
theorem fourth0297 :
    fourthInner entries0295 entries0296 entries0297 entries0298 entries0299 = true := by
  cega

/-- The tests of the fourth differences of the row `298` pass on the stored numbers of the
rows `296`, `297`, `298`, `299`, `300`. -/
theorem fourth0298 :
    fourthInner entries0296 entries0297 entries0298 entries0299 entries0300 = true := by
  cega

/-- The tests of the fourth differences of the row `299` pass on the stored numbers of the
rows `297`, `298`, `299`, `300`, `301`. -/
theorem fourth0299 :
    fourthInner entries0297 entries0298 entries0299 entries0300 entries0301 = true := by
  cega

/-- The tests of the fourth differences of the row `300` pass on the stored numbers of the
rows `298`, `299`, `300`, `301`, `302`. -/
theorem fourth0300 :
    fourthInner entries0298 entries0299 entries0300 entries0301 entries0302 = true := by
  cega

/-- The tests of the fourth differences of the row `301` pass on the stored numbers of the
rows `299`, `300`, `301`, `302`, `303`. -/
theorem fourth0301 :
    fourthInner entries0299 entries0300 entries0301 entries0302 entries0303 = true := by
  cega

/-- The tests of the fourth differences of the row `302` pass on the stored numbers of the
rows `300`, `301`, `302`, `303`, `304`. -/
theorem fourth0302 :
    fourthInner entries0300 entries0301 entries0302 entries0303 entries0304 = true := by
  cega

/-- The tests of the fourth differences of the row `303` pass on the stored numbers of the
rows `301`, `302`, `303`, `304`, `305`. -/
theorem fourth0303 :
    fourthInner entries0301 entries0302 entries0303 entries0304 entries0305 = true := by
  cega

/-- The test `fourthTest j` passes for `296 ≤ j ≤ 303`. -/
theorem fourth037_spec (j : ℕ) (ha : 296 ≤ j) (hb : j ≤ 303) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0294_eq entries0295_eq entries0296_eq entries0297_eq entries0298_eq
      fourth0296
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0295_eq entries0296_eq entries0297_eq entries0298_eq entries0299_eq
      fourth0297
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0296_eq entries0297_eq entries0298_eq entries0299_eq entries0300_eq
      fourth0298
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0297_eq entries0298_eq entries0299_eq entries0300_eq entries0301_eq
      fourth0299
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0298_eq entries0299_eq entries0300_eq entries0301_eq entries0302_eq
      fourth0300
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0299_eq entries0300_eq entries0301_eq entries0302_eq entries0303_eq
      fourth0301
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0300_eq entries0301_eq entries0302_eq entries0303_eq entries0304_eq
      fourth0302
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0301_eq entries0302_eq entries0303_eq entries0304_eq entries0305_eq
      fourth0303

end NavierStokes.Nonuniqueness.Exact.November.Strain
