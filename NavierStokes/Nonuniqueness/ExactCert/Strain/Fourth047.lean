/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries046
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries047
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries048
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth039

/-!
# The rows 376 to 383 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `376` to `383` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0376` to `fourth0383` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth047_spec` (one example): `fourthTest j` passes for the rows `376` to `383`.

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

/-- The tests of the fourth differences of the row `376` pass on the stored numbers of the
rows `374`, `375`, `376`, `377`, `378`. -/
theorem fourth0376 :
    fourthInner entries0374 entries0375 entries0376 entries0377 entries0378 = true := by
  cega

/-- The tests of the fourth differences of the row `377` pass on the stored numbers of the
rows `375`, `376`, `377`, `378`, `379`. -/
theorem fourth0377 :
    fourthInner entries0375 entries0376 entries0377 entries0378 entries0379 = true := by
  cega

/-- The tests of the fourth differences of the row `378` pass on the stored numbers of the
rows `376`, `377`, `378`, `379`, `380`. -/
theorem fourth0378 :
    fourthInner entries0376 entries0377 entries0378 entries0379 entries0380 = true := by
  cega

/-- The tests of the fourth differences of the row `379` pass on the stored numbers of the
rows `377`, `378`, `379`, `380`, `381`. -/
theorem fourth0379 :
    fourthInner entries0377 entries0378 entries0379 entries0380 entries0381 = true := by
  cega

/-- The tests of the fourth differences of the row `380` pass on the stored numbers of the
rows `378`, `379`, `380`, `381`, `382`. -/
theorem fourth0380 :
    fourthInner entries0378 entries0379 entries0380 entries0381 entries0382 = true := by
  cega

/-- The tests of the fourth differences of the row `381` pass on the stored numbers of the
rows `379`, `380`, `381`, `382`, `383`. -/
theorem fourth0381 :
    fourthInner entries0379 entries0380 entries0381 entries0382 entries0383 = true := by
  cega

/-- The tests of the fourth differences of the row `382` pass on the stored numbers of the
rows `380`, `381`, `382`, `383`, `384`. -/
theorem fourth0382 :
    fourthInner entries0380 entries0381 entries0382 entries0383 entries0384 = true := by
  cega

/-- The tests of the fourth differences of the row `383` pass on the stored numbers of the
rows `381`, `382`, `383`, `384`, `385`. -/
theorem fourth0383 :
    fourthInner entries0381 entries0382 entries0383 entries0384 entries0385 = true := by
  cega

/-- The test `fourthTest j` passes for `376 ≤ j ≤ 383`. -/
theorem fourth047_spec (j : ℕ) (ha : 376 ≤ j) (hb : j ≤ 383) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0374_eq entries0375_eq entries0376_eq entries0377_eq entries0378_eq
      fourth0376
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0375_eq entries0376_eq entries0377_eq entries0378_eq entries0379_eq
      fourth0377
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0376_eq entries0377_eq entries0378_eq entries0379_eq entries0380_eq
      fourth0378
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0377_eq entries0378_eq entries0379_eq entries0380_eq entries0381_eq
      fourth0379
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0378_eq entries0379_eq entries0380_eq entries0381_eq entries0382_eq
      fourth0380
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0379_eq entries0380_eq entries0381_eq entries0382_eq entries0383_eq
      fourth0381
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0380_eq entries0381_eq entries0382_eq entries0383_eq entries0384_eq
      fourth0382
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0381_eq entries0382_eq entries0383_eq entries0384_eq entries0385_eq
      fourth0383

end NavierStokes.Nonuniqueness.Exact.November.Strain
