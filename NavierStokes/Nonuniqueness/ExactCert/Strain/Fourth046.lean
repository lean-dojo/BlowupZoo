/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries045
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries046
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries047
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth038

/-!
# The rows 368 to 375 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `368` to `375` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0368` to `fourth0375` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth046_spec` (one example): `fourthTest j` passes for the rows `368` to `375`.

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

/-- The tests of the fourth differences of the row `368` pass on the stored numbers of the
rows `366`, `367`, `368`, `369`, `370`. -/
theorem fourth0368 :
    fourthInner entries0366 entries0367 entries0368 entries0369 entries0370 = true := by
  cega

/-- The tests of the fourth differences of the row `369` pass on the stored numbers of the
rows `367`, `368`, `369`, `370`, `371`. -/
theorem fourth0369 :
    fourthInner entries0367 entries0368 entries0369 entries0370 entries0371 = true := by
  cega

/-- The tests of the fourth differences of the row `370` pass on the stored numbers of the
rows `368`, `369`, `370`, `371`, `372`. -/
theorem fourth0370 :
    fourthInner entries0368 entries0369 entries0370 entries0371 entries0372 = true := by
  cega

/-- The tests of the fourth differences of the row `371` pass on the stored numbers of the
rows `369`, `370`, `371`, `372`, `373`. -/
theorem fourth0371 :
    fourthInner entries0369 entries0370 entries0371 entries0372 entries0373 = true := by
  cega

/-- The tests of the fourth differences of the row `372` pass on the stored numbers of the
rows `370`, `371`, `372`, `373`, `374`. -/
theorem fourth0372 :
    fourthInner entries0370 entries0371 entries0372 entries0373 entries0374 = true := by
  cega

/-- The tests of the fourth differences of the row `373` pass on the stored numbers of the
rows `371`, `372`, `373`, `374`, `375`. -/
theorem fourth0373 :
    fourthInner entries0371 entries0372 entries0373 entries0374 entries0375 = true := by
  cega

/-- The tests of the fourth differences of the row `374` pass on the stored numbers of the
rows `372`, `373`, `374`, `375`, `376`. -/
theorem fourth0374 :
    fourthInner entries0372 entries0373 entries0374 entries0375 entries0376 = true := by
  cega

/-- The tests of the fourth differences of the row `375` pass on the stored numbers of the
rows `373`, `374`, `375`, `376`, `377`. -/
theorem fourth0375 :
    fourthInner entries0373 entries0374 entries0375 entries0376 entries0377 = true := by
  cega

/-- The test `fourthTest j` passes for `368 ≤ j ≤ 375`. -/
theorem fourth046_spec (j : ℕ) (ha : 368 ≤ j) (hb : j ≤ 375) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0366_eq entries0367_eq entries0368_eq entries0369_eq entries0370_eq
      fourth0368
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0367_eq entries0368_eq entries0369_eq entries0370_eq entries0371_eq
      fourth0369
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0368_eq entries0369_eq entries0370_eq entries0371_eq entries0372_eq
      fourth0370
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0369_eq entries0370_eq entries0371_eq entries0372_eq entries0373_eq
      fourth0371
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0370_eq entries0371_eq entries0372_eq entries0373_eq entries0374_eq
      fourth0372
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0371_eq entries0372_eq entries0373_eq entries0374_eq entries0375_eq
      fourth0373
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0372_eq entries0373_eq entries0374_eq entries0375_eq entries0376_eq
      fourth0374
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0373_eq entries0374_eq entries0375_eq entries0376_eq entries0377_eq
      fourth0375

end NavierStokes.Nonuniqueness.Exact.November.Strain
