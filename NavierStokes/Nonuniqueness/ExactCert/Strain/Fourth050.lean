/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries049
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries050
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries051
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth042

/-!
# The rows 400 to 407 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `400` to `407` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0400` to `fourth0407` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth050_spec` (one example): `fourthTest j` passes for the rows `400` to `407`.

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

/-- The tests of the fourth differences of the row `400` pass on the stored numbers of the
rows `398`, `399`, `400`, `401`, `402`. -/
theorem fourth0400 :
    fourthInner entries0398 entries0399 entries0400 entries0401 entries0402 = true := by
  cega

/-- The tests of the fourth differences of the row `401` pass on the stored numbers of the
rows `399`, `400`, `401`, `402`, `403`. -/
theorem fourth0401 :
    fourthInner entries0399 entries0400 entries0401 entries0402 entries0403 = true := by
  cega

/-- The tests of the fourth differences of the row `402` pass on the stored numbers of the
rows `400`, `401`, `402`, `403`, `404`. -/
theorem fourth0402 :
    fourthInner entries0400 entries0401 entries0402 entries0403 entries0404 = true := by
  cega

/-- The tests of the fourth differences of the row `403` pass on the stored numbers of the
rows `401`, `402`, `403`, `404`, `405`. -/
theorem fourth0403 :
    fourthInner entries0401 entries0402 entries0403 entries0404 entries0405 = true := by
  cega

/-- The tests of the fourth differences of the row `404` pass on the stored numbers of the
rows `402`, `403`, `404`, `405`, `406`. -/
theorem fourth0404 :
    fourthInner entries0402 entries0403 entries0404 entries0405 entries0406 = true := by
  cega

/-- The tests of the fourth differences of the row `405` pass on the stored numbers of the
rows `403`, `404`, `405`, `406`, `407`. -/
theorem fourth0405 :
    fourthInner entries0403 entries0404 entries0405 entries0406 entries0407 = true := by
  cega

/-- The tests of the fourth differences of the row `406` pass on the stored numbers of the
rows `404`, `405`, `406`, `407`, `408`. -/
theorem fourth0406 :
    fourthInner entries0404 entries0405 entries0406 entries0407 entries0408 = true := by
  cega

/-- The tests of the fourth differences of the row `407` pass on the stored numbers of the
rows `405`, `406`, `407`, `408`, `409`. -/
theorem fourth0407 :
    fourthInner entries0405 entries0406 entries0407 entries0408 entries0409 = true := by
  cega

/-- The test `fourthTest j` passes for `400 ≤ j ≤ 407`. -/
theorem fourth050_spec (j : ℕ) (ha : 400 ≤ j) (hb : j ≤ 407) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0398_eq entries0399_eq entries0400_eq entries0401_eq entries0402_eq
      fourth0400
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0399_eq entries0400_eq entries0401_eq entries0402_eq entries0403_eq
      fourth0401
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0400_eq entries0401_eq entries0402_eq entries0403_eq entries0404_eq
      fourth0402
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0401_eq entries0402_eq entries0403_eq entries0404_eq entries0405_eq
      fourth0403
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0402_eq entries0403_eq entries0404_eq entries0405_eq entries0406_eq
      fourth0404
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0403_eq entries0404_eq entries0405_eq entries0406_eq entries0407_eq
      fourth0405
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0404_eq entries0405_eq entries0406_eq entries0407_eq entries0408_eq
      fourth0406
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0405_eq entries0406_eq entries0407_eq entries0408_eq entries0409_eq
      fourth0407

end NavierStokes.Nonuniqueness.Exact.November.Strain
