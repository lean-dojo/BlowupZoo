/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries053
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries054
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries055
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth046

/-!
# The rows 432 to 439 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `432` to `439` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0432` to `fourth0439` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth054_spec` (one example): `fourthTest j` passes for the rows `432` to `439`.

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

/-- The tests of the fourth differences of the row `432` pass on the stored numbers of the
rows `430`, `431`, `432`, `433`, `434`. -/
theorem fourth0432 :
    fourthInner entries0430 entries0431 entries0432 entries0433 entries0434 = true := by
  cega

/-- The tests of the fourth differences of the row `433` pass on the stored numbers of the
rows `431`, `432`, `433`, `434`, `435`. -/
theorem fourth0433 :
    fourthInner entries0431 entries0432 entries0433 entries0434 entries0435 = true := by
  cega

/-- The tests of the fourth differences of the row `434` pass on the stored numbers of the
rows `432`, `433`, `434`, `435`, `436`. -/
theorem fourth0434 :
    fourthInner entries0432 entries0433 entries0434 entries0435 entries0436 = true := by
  cega

/-- The tests of the fourth differences of the row `435` pass on the stored numbers of the
rows `433`, `434`, `435`, `436`, `437`. -/
theorem fourth0435 :
    fourthInner entries0433 entries0434 entries0435 entries0436 entries0437 = true := by
  cega

/-- The tests of the fourth differences of the row `436` pass on the stored numbers of the
rows `434`, `435`, `436`, `437`, `438`. -/
theorem fourth0436 :
    fourthInner entries0434 entries0435 entries0436 entries0437 entries0438 = true := by
  cega

/-- The tests of the fourth differences of the row `437` pass on the stored numbers of the
rows `435`, `436`, `437`, `438`, `439`. -/
theorem fourth0437 :
    fourthInner entries0435 entries0436 entries0437 entries0438 entries0439 = true := by
  cega

/-- The tests of the fourth differences of the row `438` pass on the stored numbers of the
rows `436`, `437`, `438`, `439`, `440`. -/
theorem fourth0438 :
    fourthInner entries0436 entries0437 entries0438 entries0439 entries0440 = true := by
  cega

/-- The tests of the fourth differences of the row `439` pass on the stored numbers of the
rows `437`, `438`, `439`, `440`, `441`. -/
theorem fourth0439 :
    fourthInner entries0437 entries0438 entries0439 entries0440 entries0441 = true := by
  cega

/-- The test `fourthTest j` passes for `432 ≤ j ≤ 439`. -/
theorem fourth054_spec (j : ℕ) (ha : 432 ≤ j) (hb : j ≤ 439) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0430_eq entries0431_eq entries0432_eq entries0433_eq entries0434_eq
      fourth0432
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0431_eq entries0432_eq entries0433_eq entries0434_eq entries0435_eq
      fourth0433
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0432_eq entries0433_eq entries0434_eq entries0435_eq entries0436_eq
      fourth0434
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0433_eq entries0434_eq entries0435_eq entries0436_eq entries0437_eq
      fourth0435
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0434_eq entries0435_eq entries0436_eq entries0437_eq entries0438_eq
      fourth0436
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0435_eq entries0436_eq entries0437_eq entries0438_eq entries0439_eq
      fourth0437
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0436_eq entries0437_eq entries0438_eq entries0439_eq entries0440_eq
      fourth0438
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0437_eq entries0438_eq entries0439_eq entries0440_eq entries0441_eq
      fourth0439

end NavierStokes.Nonuniqueness.Exact.November.Strain
