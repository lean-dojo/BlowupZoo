/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries047
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries048
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries049
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth040

/-!
# The rows 384 to 391 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `384` to `391` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0384` to `fourth0391` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth048_spec` (one example): `fourthTest j` passes for the rows `384` to `391`.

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

/-- The tests of the fourth differences of the row `384` pass on the stored numbers of the
rows `382`, `383`, `384`, `385`, `386`. -/
theorem fourth0384 :
    fourthInner entries0382 entries0383 entries0384 entries0385 entries0386 = true := by
  cega

/-- The tests of the fourth differences of the row `385` pass on the stored numbers of the
rows `383`, `384`, `385`, `386`, `387`. -/
theorem fourth0385 :
    fourthInner entries0383 entries0384 entries0385 entries0386 entries0387 = true := by
  cega

/-- The tests of the fourth differences of the row `386` pass on the stored numbers of the
rows `384`, `385`, `386`, `387`, `388`. -/
theorem fourth0386 :
    fourthInner entries0384 entries0385 entries0386 entries0387 entries0388 = true := by
  cega

/-- The tests of the fourth differences of the row `387` pass on the stored numbers of the
rows `385`, `386`, `387`, `388`, `389`. -/
theorem fourth0387 :
    fourthInner entries0385 entries0386 entries0387 entries0388 entries0389 = true := by
  cega

/-- The tests of the fourth differences of the row `388` pass on the stored numbers of the
rows `386`, `387`, `388`, `389`, `390`. -/
theorem fourth0388 :
    fourthInner entries0386 entries0387 entries0388 entries0389 entries0390 = true := by
  cega

/-- The tests of the fourth differences of the row `389` pass on the stored numbers of the
rows `387`, `388`, `389`, `390`, `391`. -/
theorem fourth0389 :
    fourthInner entries0387 entries0388 entries0389 entries0390 entries0391 = true := by
  cega

/-- The tests of the fourth differences of the row `390` pass on the stored numbers of the
rows `388`, `389`, `390`, `391`, `392`. -/
theorem fourth0390 :
    fourthInner entries0388 entries0389 entries0390 entries0391 entries0392 = true := by
  cega

/-- The tests of the fourth differences of the row `391` pass on the stored numbers of the
rows `389`, `390`, `391`, `392`, `393`. -/
theorem fourth0391 :
    fourthInner entries0389 entries0390 entries0391 entries0392 entries0393 = true := by
  cega

/-- The test `fourthTest j` passes for `384 ≤ j ≤ 391`. -/
theorem fourth048_spec (j : ℕ) (ha : 384 ≤ j) (hb : j ≤ 391) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0382_eq entries0383_eq entries0384_eq entries0385_eq entries0386_eq
      fourth0384
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0383_eq entries0384_eq entries0385_eq entries0386_eq entries0387_eq
      fourth0385
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0384_eq entries0385_eq entries0386_eq entries0387_eq entries0388_eq
      fourth0386
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0385_eq entries0386_eq entries0387_eq entries0388_eq entries0389_eq
      fourth0387
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0386_eq entries0387_eq entries0388_eq entries0389_eq entries0390_eq
      fourth0388
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0387_eq entries0388_eq entries0389_eq entries0390_eq entries0391_eq
      fourth0389
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0388_eq entries0389_eq entries0390_eq entries0391_eq entries0392_eq
      fourth0390
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0389_eq entries0390_eq entries0391_eq entries0392_eq entries0393_eq
      fourth0391

end NavierStokes.Nonuniqueness.Exact.November.Strain
