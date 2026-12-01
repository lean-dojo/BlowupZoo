/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries055
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries056
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries057
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth048

/-!
# The rows 448 to 455 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `448` to `455` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0448` to `fourth0455` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth056_spec` (one example): `fourthTest j` passes for the rows `448` to `455`.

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

/-- The tests of the fourth differences of the row `448` pass on the stored numbers of the
rows `446`, `447`, `448`, `449`, `450`. -/
theorem fourth0448 :
    fourthInner entries0446 entries0447 entries0448 entries0449 entries0450 = true := by
  cega

/-- The tests of the fourth differences of the row `449` pass on the stored numbers of the
rows `447`, `448`, `449`, `450`, `451`. -/
theorem fourth0449 :
    fourthInner entries0447 entries0448 entries0449 entries0450 entries0451 = true := by
  cega

/-- The tests of the fourth differences of the row `450` pass on the stored numbers of the
rows `448`, `449`, `450`, `451`, `452`. -/
theorem fourth0450 :
    fourthInner entries0448 entries0449 entries0450 entries0451 entries0452 = true := by
  cega

/-- The tests of the fourth differences of the row `451` pass on the stored numbers of the
rows `449`, `450`, `451`, `452`, `453`. -/
theorem fourth0451 :
    fourthInner entries0449 entries0450 entries0451 entries0452 entries0453 = true := by
  cega

/-- The tests of the fourth differences of the row `452` pass on the stored numbers of the
rows `450`, `451`, `452`, `453`, `454`. -/
theorem fourth0452 :
    fourthInner entries0450 entries0451 entries0452 entries0453 entries0454 = true := by
  cega

/-- The tests of the fourth differences of the row `453` pass on the stored numbers of the
rows `451`, `452`, `453`, `454`, `455`. -/
theorem fourth0453 :
    fourthInner entries0451 entries0452 entries0453 entries0454 entries0455 = true := by
  cega

/-- The tests of the fourth differences of the row `454` pass on the stored numbers of the
rows `452`, `453`, `454`, `455`, `456`. -/
theorem fourth0454 :
    fourthInner entries0452 entries0453 entries0454 entries0455 entries0456 = true := by
  cega

/-- The tests of the fourth differences of the row `455` pass on the stored numbers of the
rows `453`, `454`, `455`, `456`, `457`. -/
theorem fourth0455 :
    fourthInner entries0453 entries0454 entries0455 entries0456 entries0457 = true := by
  cega

/-- The test `fourthTest j` passes for `448 ≤ j ≤ 455`. -/
theorem fourth056_spec (j : ℕ) (ha : 448 ≤ j) (hb : j ≤ 455) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0446_eq entries0447_eq entries0448_eq entries0449_eq entries0450_eq
      fourth0448
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0447_eq entries0448_eq entries0449_eq entries0450_eq entries0451_eq
      fourth0449
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0448_eq entries0449_eq entries0450_eq entries0451_eq entries0452_eq
      fourth0450
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0449_eq entries0450_eq entries0451_eq entries0452_eq entries0453_eq
      fourth0451
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0450_eq entries0451_eq entries0452_eq entries0453_eq entries0454_eq
      fourth0452
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0451_eq entries0452_eq entries0453_eq entries0454_eq entries0455_eq
      fourth0453
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0452_eq entries0453_eq entries0454_eq entries0455_eq entries0456_eq
      fourth0454
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0453_eq entries0454_eq entries0455_eq entries0456_eq entries0457_eq
      fourth0455

end NavierStokes.Nonuniqueness.Exact.November.Strain
