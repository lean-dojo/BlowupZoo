/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries067
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries068
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries069
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth060

/-!
# The rows 544 to 551 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `544` to `551` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0544` to `fourth0551` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth068_spec` (one example): `fourthTest j` passes for the rows `544` to `551`.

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

/-- The tests of the fourth differences of the row `544` pass on the stored numbers of the
rows `542`, `543`, `544`, `545`, `546`. -/
theorem fourth0544 :
    fourthInner entries0542 entries0543 entries0544 entries0545 entries0546 = true := by
  cega

/-- The tests of the fourth differences of the row `545` pass on the stored numbers of the
rows `543`, `544`, `545`, `546`, `547`. -/
theorem fourth0545 :
    fourthInner entries0543 entries0544 entries0545 entries0546 entries0547 = true := by
  cega

/-- The tests of the fourth differences of the row `546` pass on the stored numbers of the
rows `544`, `545`, `546`, `547`, `548`. -/
theorem fourth0546 :
    fourthInner entries0544 entries0545 entries0546 entries0547 entries0548 = true := by
  cega

/-- The tests of the fourth differences of the row `547` pass on the stored numbers of the
rows `545`, `546`, `547`, `548`, `549`. -/
theorem fourth0547 :
    fourthInner entries0545 entries0546 entries0547 entries0548 entries0549 = true := by
  cega

/-- The tests of the fourth differences of the row `548` pass on the stored numbers of the
rows `546`, `547`, `548`, `549`, `550`. -/
theorem fourth0548 :
    fourthInner entries0546 entries0547 entries0548 entries0549 entries0550 = true := by
  cega

/-- The tests of the fourth differences of the row `549` pass on the stored numbers of the
rows `547`, `548`, `549`, `550`, `551`. -/
theorem fourth0549 :
    fourthInner entries0547 entries0548 entries0549 entries0550 entries0551 = true := by
  cega

/-- The tests of the fourth differences of the row `550` pass on the stored numbers of the
rows `548`, `549`, `550`, `551`, `552`. -/
theorem fourth0550 :
    fourthInner entries0548 entries0549 entries0550 entries0551 entries0552 = true := by
  cega

/-- The tests of the fourth differences of the row `551` pass on the stored numbers of the
rows `549`, `550`, `551`, `552`, `553`. -/
theorem fourth0551 :
    fourthInner entries0549 entries0550 entries0551 entries0552 entries0553 = true := by
  cega

/-- The test `fourthTest j` passes for `544 ≤ j ≤ 551`. -/
theorem fourth068_spec (j : ℕ) (ha : 544 ≤ j) (hb : j ≤ 551) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0542_eq entries0543_eq entries0544_eq entries0545_eq entries0546_eq
      fourth0544
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0543_eq entries0544_eq entries0545_eq entries0546_eq entries0547_eq
      fourth0545
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0544_eq entries0545_eq entries0546_eq entries0547_eq entries0548_eq
      fourth0546
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0545_eq entries0546_eq entries0547_eq entries0548_eq entries0549_eq
      fourth0547
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0546_eq entries0547_eq entries0548_eq entries0549_eq entries0550_eq
      fourth0548
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0547_eq entries0548_eq entries0549_eq entries0550_eq entries0551_eq
      fourth0549
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0548_eq entries0549_eq entries0550_eq entries0551_eq entries0552_eq
      fourth0550
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0549_eq entries0550_eq entries0551_eq entries0552_eq entries0553_eq
      fourth0551

end NavierStokes.Nonuniqueness.Exact.November.Strain
