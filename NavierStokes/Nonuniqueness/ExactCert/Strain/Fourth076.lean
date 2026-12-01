/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries075
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries076
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries077
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth068

/-!
# The rows 608 to 615 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `608` to `615` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0608` to `fourth0615` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth076_spec` (one example): `fourthTest j` passes for the rows `608` to `615`.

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

/-- The tests of the fourth differences of the row `608` pass on the stored numbers of the
rows `606`, `607`, `608`, `609`, `610`. -/
theorem fourth0608 :
    fourthInner entries0606 entries0607 entries0608 entries0609 entries0610 = true := by
  cega

/-- The tests of the fourth differences of the row `609` pass on the stored numbers of the
rows `607`, `608`, `609`, `610`, `611`. -/
theorem fourth0609 :
    fourthInner entries0607 entries0608 entries0609 entries0610 entries0611 = true := by
  cega

/-- The tests of the fourth differences of the row `610` pass on the stored numbers of the
rows `608`, `609`, `610`, `611`, `612`. -/
theorem fourth0610 :
    fourthInner entries0608 entries0609 entries0610 entries0611 entries0612 = true := by
  cega

/-- The tests of the fourth differences of the row `611` pass on the stored numbers of the
rows `609`, `610`, `611`, `612`, `613`. -/
theorem fourth0611 :
    fourthInner entries0609 entries0610 entries0611 entries0612 entries0613 = true := by
  cega

/-- The tests of the fourth differences of the row `612` pass on the stored numbers of the
rows `610`, `611`, `612`, `613`, `614`. -/
theorem fourth0612 :
    fourthInner entries0610 entries0611 entries0612 entries0613 entries0614 = true := by
  cega

/-- The tests of the fourth differences of the row `613` pass on the stored numbers of the
rows `611`, `612`, `613`, `614`, `615`. -/
theorem fourth0613 :
    fourthInner entries0611 entries0612 entries0613 entries0614 entries0615 = true := by
  cega

/-- The tests of the fourth differences of the row `614` pass on the stored numbers of the
rows `612`, `613`, `614`, `615`, `616`. -/
theorem fourth0614 :
    fourthInner entries0612 entries0613 entries0614 entries0615 entries0616 = true := by
  cega

/-- The tests of the fourth differences of the row `615` pass on the stored numbers of the
rows `613`, `614`, `615`, `616`, `617`. -/
theorem fourth0615 :
    fourthInner entries0613 entries0614 entries0615 entries0616 entries0617 = true := by
  cega

/-- The test `fourthTest j` passes for `608 ≤ j ≤ 615`. -/
theorem fourth076_spec (j : ℕ) (ha : 608 ≤ j) (hb : j ≤ 615) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0606_eq entries0607_eq entries0608_eq entries0609_eq entries0610_eq
      fourth0608
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0607_eq entries0608_eq entries0609_eq entries0610_eq entries0611_eq
      fourth0609
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0608_eq entries0609_eq entries0610_eq entries0611_eq entries0612_eq
      fourth0610
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0609_eq entries0610_eq entries0611_eq entries0612_eq entries0613_eq
      fourth0611
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0610_eq entries0611_eq entries0612_eq entries0613_eq entries0614_eq
      fourth0612
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0611_eq entries0612_eq entries0613_eq entries0614_eq entries0615_eq
      fourth0613
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0612_eq entries0613_eq entries0614_eq entries0615_eq entries0616_eq
      fourth0614
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0613_eq entries0614_eq entries0615_eq entries0616_eq entries0617_eq
      fourth0615

end NavierStokes.Nonuniqueness.Exact.November.Strain
