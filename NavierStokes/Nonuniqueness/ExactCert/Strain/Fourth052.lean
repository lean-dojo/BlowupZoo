/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries051
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries052
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries053
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth044

/-!
# The rows 416 to 423 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `416` to `423` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0416` to `fourth0423` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth052_spec` (one example): `fourthTest j` passes for the rows `416` to `423`.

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

/-- The tests of the fourth differences of the row `416` pass on the stored numbers of the
rows `414`, `415`, `416`, `417`, `418`. -/
theorem fourth0416 :
    fourthInner entries0414 entries0415 entries0416 entries0417 entries0418 = true := by
  cega

/-- The tests of the fourth differences of the row `417` pass on the stored numbers of the
rows `415`, `416`, `417`, `418`, `419`. -/
theorem fourth0417 :
    fourthInner entries0415 entries0416 entries0417 entries0418 entries0419 = true := by
  cega

/-- The tests of the fourth differences of the row `418` pass on the stored numbers of the
rows `416`, `417`, `418`, `419`, `420`. -/
theorem fourth0418 :
    fourthInner entries0416 entries0417 entries0418 entries0419 entries0420 = true := by
  cega

/-- The tests of the fourth differences of the row `419` pass on the stored numbers of the
rows `417`, `418`, `419`, `420`, `421`. -/
theorem fourth0419 :
    fourthInner entries0417 entries0418 entries0419 entries0420 entries0421 = true := by
  cega

/-- The tests of the fourth differences of the row `420` pass on the stored numbers of the
rows `418`, `419`, `420`, `421`, `422`. -/
theorem fourth0420 :
    fourthInner entries0418 entries0419 entries0420 entries0421 entries0422 = true := by
  cega

/-- The tests of the fourth differences of the row `421` pass on the stored numbers of the
rows `419`, `420`, `421`, `422`, `423`. -/
theorem fourth0421 :
    fourthInner entries0419 entries0420 entries0421 entries0422 entries0423 = true := by
  cega

/-- The tests of the fourth differences of the row `422` pass on the stored numbers of the
rows `420`, `421`, `422`, `423`, `424`. -/
theorem fourth0422 :
    fourthInner entries0420 entries0421 entries0422 entries0423 entries0424 = true := by
  cega

/-- The tests of the fourth differences of the row `423` pass on the stored numbers of the
rows `421`, `422`, `423`, `424`, `425`. -/
theorem fourth0423 :
    fourthInner entries0421 entries0422 entries0423 entries0424 entries0425 = true := by
  cega

/-- The test `fourthTest j` passes for `416 ≤ j ≤ 423`. -/
theorem fourth052_spec (j : ℕ) (ha : 416 ≤ j) (hb : j ≤ 423) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0414_eq entries0415_eq entries0416_eq entries0417_eq entries0418_eq
      fourth0416
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0415_eq entries0416_eq entries0417_eq entries0418_eq entries0419_eq
      fourth0417
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0416_eq entries0417_eq entries0418_eq entries0419_eq entries0420_eq
      fourth0418
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0417_eq entries0418_eq entries0419_eq entries0420_eq entries0421_eq
      fourth0419
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0418_eq entries0419_eq entries0420_eq entries0421_eq entries0422_eq
      fourth0420
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0419_eq entries0420_eq entries0421_eq entries0422_eq entries0423_eq
      fourth0421
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0420_eq entries0421_eq entries0422_eq entries0423_eq entries0424_eq
      fourth0422
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0421_eq entries0422_eq entries0423_eq entries0424_eq entries0425_eq
      fourth0423

end NavierStokes.Nonuniqueness.Exact.November.Strain
