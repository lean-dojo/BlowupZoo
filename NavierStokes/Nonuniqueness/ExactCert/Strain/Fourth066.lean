/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries065
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries066
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries067
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth058

/-!
# The rows 528 to 535 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `528` to `535` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0528` to `fourth0535` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth066_spec` (one example): `fourthTest j` passes for the rows `528` to `535`.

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

/-- The tests of the fourth differences of the row `528` pass on the stored numbers of the
rows `526`, `527`, `528`, `529`, `530`. -/
theorem fourth0528 :
    fourthInner entries0526 entries0527 entries0528 entries0529 entries0530 = true := by
  cega

/-- The tests of the fourth differences of the row `529` pass on the stored numbers of the
rows `527`, `528`, `529`, `530`, `531`. -/
theorem fourth0529 :
    fourthInner entries0527 entries0528 entries0529 entries0530 entries0531 = true := by
  cega

/-- The tests of the fourth differences of the row `530` pass on the stored numbers of the
rows `528`, `529`, `530`, `531`, `532`. -/
theorem fourth0530 :
    fourthInner entries0528 entries0529 entries0530 entries0531 entries0532 = true := by
  cega

/-- The tests of the fourth differences of the row `531` pass on the stored numbers of the
rows `529`, `530`, `531`, `532`, `533`. -/
theorem fourth0531 :
    fourthInner entries0529 entries0530 entries0531 entries0532 entries0533 = true := by
  cega

/-- The tests of the fourth differences of the row `532` pass on the stored numbers of the
rows `530`, `531`, `532`, `533`, `534`. -/
theorem fourth0532 :
    fourthInner entries0530 entries0531 entries0532 entries0533 entries0534 = true := by
  cega

/-- The tests of the fourth differences of the row `533` pass on the stored numbers of the
rows `531`, `532`, `533`, `534`, `535`. -/
theorem fourth0533 :
    fourthInner entries0531 entries0532 entries0533 entries0534 entries0535 = true := by
  cega

/-- The tests of the fourth differences of the row `534` pass on the stored numbers of the
rows `532`, `533`, `534`, `535`, `536`. -/
theorem fourth0534 :
    fourthInner entries0532 entries0533 entries0534 entries0535 entries0536 = true := by
  cega

/-- The tests of the fourth differences of the row `535` pass on the stored numbers of the
rows `533`, `534`, `535`, `536`, `537`. -/
theorem fourth0535 :
    fourthInner entries0533 entries0534 entries0535 entries0536 entries0537 = true := by
  cega

/-- The test `fourthTest j` passes for `528 ≤ j ≤ 535`. -/
theorem fourth066_spec (j : ℕ) (ha : 528 ≤ j) (hb : j ≤ 535) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0526_eq entries0527_eq entries0528_eq entries0529_eq entries0530_eq
      fourth0528
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0527_eq entries0528_eq entries0529_eq entries0530_eq entries0531_eq
      fourth0529
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0528_eq entries0529_eq entries0530_eq entries0531_eq entries0532_eq
      fourth0530
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0529_eq entries0530_eq entries0531_eq entries0532_eq entries0533_eq
      fourth0531
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0530_eq entries0531_eq entries0532_eq entries0533_eq entries0534_eq
      fourth0532
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0531_eq entries0532_eq entries0533_eq entries0534_eq entries0535_eq
      fourth0533
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0532_eq entries0533_eq entries0534_eq entries0535_eq entries0536_eq
      fourth0534
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0533_eq entries0534_eq entries0535_eq entries0536_eq entries0537_eq
      fourth0535

end NavierStokes.Nonuniqueness.Exact.November.Strain
