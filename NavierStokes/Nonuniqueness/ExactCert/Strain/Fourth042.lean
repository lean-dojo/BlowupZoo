/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries041
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries042
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries043
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth034

/-!
# The rows 336 to 343 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `336` to `343` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0336` to `fourth0343` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth042_spec` (one example): `fourthTest j` passes for the rows `336` to `343`.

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

/-- The tests of the fourth differences of the row `336` pass on the stored numbers of the
rows `334`, `335`, `336`, `337`, `338`. -/
theorem fourth0336 :
    fourthInner entries0334 entries0335 entries0336 entries0337 entries0338 = true := by
  cega

/-- The tests of the fourth differences of the row `337` pass on the stored numbers of the
rows `335`, `336`, `337`, `338`, `339`. -/
theorem fourth0337 :
    fourthInner entries0335 entries0336 entries0337 entries0338 entries0339 = true := by
  cega

/-- The tests of the fourth differences of the row `338` pass on the stored numbers of the
rows `336`, `337`, `338`, `339`, `340`. -/
theorem fourth0338 :
    fourthInner entries0336 entries0337 entries0338 entries0339 entries0340 = true := by
  cega

/-- The tests of the fourth differences of the row `339` pass on the stored numbers of the
rows `337`, `338`, `339`, `340`, `341`. -/
theorem fourth0339 :
    fourthInner entries0337 entries0338 entries0339 entries0340 entries0341 = true := by
  cega

/-- The tests of the fourth differences of the row `340` pass on the stored numbers of the
rows `338`, `339`, `340`, `341`, `342`. -/
theorem fourth0340 :
    fourthInner entries0338 entries0339 entries0340 entries0341 entries0342 = true := by
  cega

/-- The tests of the fourth differences of the row `341` pass on the stored numbers of the
rows `339`, `340`, `341`, `342`, `343`. -/
theorem fourth0341 :
    fourthInner entries0339 entries0340 entries0341 entries0342 entries0343 = true := by
  cega

/-- The tests of the fourth differences of the row `342` pass on the stored numbers of the
rows `340`, `341`, `342`, `343`, `344`. -/
theorem fourth0342 :
    fourthInner entries0340 entries0341 entries0342 entries0343 entries0344 = true := by
  cega

/-- The tests of the fourth differences of the row `343` pass on the stored numbers of the
rows `341`, `342`, `343`, `344`, `345`. -/
theorem fourth0343 :
    fourthInner entries0341 entries0342 entries0343 entries0344 entries0345 = true := by
  cega

/-- The test `fourthTest j` passes for `336 ≤ j ≤ 343`. -/
theorem fourth042_spec (j : ℕ) (ha : 336 ≤ j) (hb : j ≤ 343) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0334_eq entries0335_eq entries0336_eq entries0337_eq entries0338_eq
      fourth0336
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0335_eq entries0336_eq entries0337_eq entries0338_eq entries0339_eq
      fourth0337
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0336_eq entries0337_eq entries0338_eq entries0339_eq entries0340_eq
      fourth0338
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0337_eq entries0338_eq entries0339_eq entries0340_eq entries0341_eq
      fourth0339
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0338_eq entries0339_eq entries0340_eq entries0341_eq entries0342_eq
      fourth0340
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0339_eq entries0340_eq entries0341_eq entries0342_eq entries0343_eq
      fourth0341
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0340_eq entries0341_eq entries0342_eq entries0343_eq entries0344_eq
      fourth0342
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0341_eq entries0342_eq entries0343_eq entries0344_eq entries0345_eq
      fourth0343

end NavierStokes.Nonuniqueness.Exact.November.Strain
