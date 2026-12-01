/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries074
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries075
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries076
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth067

/-!
# The rows 600 to 607 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `600` to `607` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0600` to `fourth0607` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth075_spec` (one example): `fourthTest j` passes for the rows `600` to `607`.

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

/-- The tests of the fourth differences of the row `600` pass on the stored numbers of the
rows `598`, `599`, `600`, `601`, `602`. -/
theorem fourth0600 :
    fourthInner entries0598 entries0599 entries0600 entries0601 entries0602 = true := by
  cega

/-- The tests of the fourth differences of the row `601` pass on the stored numbers of the
rows `599`, `600`, `601`, `602`, `603`. -/
theorem fourth0601 :
    fourthInner entries0599 entries0600 entries0601 entries0602 entries0603 = true := by
  cega

/-- The tests of the fourth differences of the row `602` pass on the stored numbers of the
rows `600`, `601`, `602`, `603`, `604`. -/
theorem fourth0602 :
    fourthInner entries0600 entries0601 entries0602 entries0603 entries0604 = true := by
  cega

/-- The tests of the fourth differences of the row `603` pass on the stored numbers of the
rows `601`, `602`, `603`, `604`, `605`. -/
theorem fourth0603 :
    fourthInner entries0601 entries0602 entries0603 entries0604 entries0605 = true := by
  cega

/-- The tests of the fourth differences of the row `604` pass on the stored numbers of the
rows `602`, `603`, `604`, `605`, `606`. -/
theorem fourth0604 :
    fourthInner entries0602 entries0603 entries0604 entries0605 entries0606 = true := by
  cega

/-- The tests of the fourth differences of the row `605` pass on the stored numbers of the
rows `603`, `604`, `605`, `606`, `607`. -/
theorem fourth0605 :
    fourthInner entries0603 entries0604 entries0605 entries0606 entries0607 = true := by
  cega

/-- The tests of the fourth differences of the row `606` pass on the stored numbers of the
rows `604`, `605`, `606`, `607`, `608`. -/
theorem fourth0606 :
    fourthInner entries0604 entries0605 entries0606 entries0607 entries0608 = true := by
  cega

/-- The tests of the fourth differences of the row `607` pass on the stored numbers of the
rows `605`, `606`, `607`, `608`, `609`. -/
theorem fourth0607 :
    fourthInner entries0605 entries0606 entries0607 entries0608 entries0609 = true := by
  cega

/-- The test `fourthTest j` passes for `600 ≤ j ≤ 607`. -/
theorem fourth075_spec (j : ℕ) (ha : 600 ≤ j) (hb : j ≤ 607) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0598_eq entries0599_eq entries0600_eq entries0601_eq entries0602_eq
      fourth0600
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0599_eq entries0600_eq entries0601_eq entries0602_eq entries0603_eq
      fourth0601
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0600_eq entries0601_eq entries0602_eq entries0603_eq entries0604_eq
      fourth0602
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0601_eq entries0602_eq entries0603_eq entries0604_eq entries0605_eq
      fourth0603
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0602_eq entries0603_eq entries0604_eq entries0605_eq entries0606_eq
      fourth0604
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0603_eq entries0604_eq entries0605_eq entries0606_eq entries0607_eq
      fourth0605
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0604_eq entries0605_eq entries0606_eq entries0607_eq entries0608_eq
      fourth0606
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0605_eq entries0606_eq entries0607_eq entries0608_eq entries0609_eq
      fourth0607

end NavierStokes.Nonuniqueness.Exact.November.Strain
