/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries066
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries067
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries068
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth059

/-!
# The rows 536 to 543 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `536` to `543` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0536` to `fourth0543` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth067_spec` (one example): `fourthTest j` passes for the rows `536` to `543`.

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

/-- The tests of the fourth differences of the row `536` pass on the stored numbers of the
rows `534`, `535`, `536`, `537`, `538`. -/
theorem fourth0536 :
    fourthInner entries0534 entries0535 entries0536 entries0537 entries0538 = true := by
  cega

/-- The tests of the fourth differences of the row `537` pass on the stored numbers of the
rows `535`, `536`, `537`, `538`, `539`. -/
theorem fourth0537 :
    fourthInner entries0535 entries0536 entries0537 entries0538 entries0539 = true := by
  cega

/-- The tests of the fourth differences of the row `538` pass on the stored numbers of the
rows `536`, `537`, `538`, `539`, `540`. -/
theorem fourth0538 :
    fourthInner entries0536 entries0537 entries0538 entries0539 entries0540 = true := by
  cega

/-- The tests of the fourth differences of the row `539` pass on the stored numbers of the
rows `537`, `538`, `539`, `540`, `541`. -/
theorem fourth0539 :
    fourthInner entries0537 entries0538 entries0539 entries0540 entries0541 = true := by
  cega

/-- The tests of the fourth differences of the row `540` pass on the stored numbers of the
rows `538`, `539`, `540`, `541`, `542`. -/
theorem fourth0540 :
    fourthInner entries0538 entries0539 entries0540 entries0541 entries0542 = true := by
  cega

/-- The tests of the fourth differences of the row `541` pass on the stored numbers of the
rows `539`, `540`, `541`, `542`, `543`. -/
theorem fourth0541 :
    fourthInner entries0539 entries0540 entries0541 entries0542 entries0543 = true := by
  cega

/-- The tests of the fourth differences of the row `542` pass on the stored numbers of the
rows `540`, `541`, `542`, `543`, `544`. -/
theorem fourth0542 :
    fourthInner entries0540 entries0541 entries0542 entries0543 entries0544 = true := by
  cega

/-- The tests of the fourth differences of the row `543` pass on the stored numbers of the
rows `541`, `542`, `543`, `544`, `545`. -/
theorem fourth0543 :
    fourthInner entries0541 entries0542 entries0543 entries0544 entries0545 = true := by
  cega

/-- The test `fourthTest j` passes for `536 ≤ j ≤ 543`. -/
theorem fourth067_spec (j : ℕ) (ha : 536 ≤ j) (hb : j ≤ 543) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0534_eq entries0535_eq entries0536_eq entries0537_eq entries0538_eq
      fourth0536
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0535_eq entries0536_eq entries0537_eq entries0538_eq entries0539_eq
      fourth0537
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0536_eq entries0537_eq entries0538_eq entries0539_eq entries0540_eq
      fourth0538
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0537_eq entries0538_eq entries0539_eq entries0540_eq entries0541_eq
      fourth0539
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0538_eq entries0539_eq entries0540_eq entries0541_eq entries0542_eq
      fourth0540
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0539_eq entries0540_eq entries0541_eq entries0542_eq entries0543_eq
      fourth0541
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0540_eq entries0541_eq entries0542_eq entries0543_eq entries0544_eq
      fourth0542
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0541_eq entries0542_eq entries0543_eq entries0544_eq entries0545_eq
      fourth0543

end NavierStokes.Nonuniqueness.Exact.November.Strain
