/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries062
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries063
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries064
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth055

/-!
# The rows 504 to 511 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `504` to `511` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0504` to `fourth0511` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth063_spec` (one example): `fourthTest j` passes for the rows `504` to `511`.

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

/-- The tests of the fourth differences of the row `504` pass on the stored numbers of the
rows `502`, `503`, `504`, `505`, `506`. -/
theorem fourth0504 :
    fourthInner entries0502 entries0503 entries0504 entries0505 entries0506 = true := by
  cega

/-- The tests of the fourth differences of the row `505` pass on the stored numbers of the
rows `503`, `504`, `505`, `506`, `507`. -/
theorem fourth0505 :
    fourthInner entries0503 entries0504 entries0505 entries0506 entries0507 = true := by
  cega

/-- The tests of the fourth differences of the row `506` pass on the stored numbers of the
rows `504`, `505`, `506`, `507`, `508`. -/
theorem fourth0506 :
    fourthInner entries0504 entries0505 entries0506 entries0507 entries0508 = true := by
  cega

/-- The tests of the fourth differences of the row `507` pass on the stored numbers of the
rows `505`, `506`, `507`, `508`, `509`. -/
theorem fourth0507 :
    fourthInner entries0505 entries0506 entries0507 entries0508 entries0509 = true := by
  cega

/-- The tests of the fourth differences of the row `508` pass on the stored numbers of the
rows `506`, `507`, `508`, `509`, `510`. -/
theorem fourth0508 :
    fourthInner entries0506 entries0507 entries0508 entries0509 entries0510 = true := by
  cega

/-- The tests of the fourth differences of the row `509` pass on the stored numbers of the
rows `507`, `508`, `509`, `510`, `511`. -/
theorem fourth0509 :
    fourthInner entries0507 entries0508 entries0509 entries0510 entries0511 = true := by
  cega

/-- The tests of the fourth differences of the row `510` pass on the stored numbers of the
rows `508`, `509`, `510`, `511`, `512`. -/
theorem fourth0510 :
    fourthInner entries0508 entries0509 entries0510 entries0511 entries0512 = true := by
  cega

/-- The tests of the fourth differences of the row `511` pass on the stored numbers of the
rows `509`, `510`, `511`, `512`, `513`. -/
theorem fourth0511 :
    fourthInner entries0509 entries0510 entries0511 entries0512 entries0513 = true := by
  cega

/-- The test `fourthTest j` passes for `504 ≤ j ≤ 511`. -/
theorem fourth063_spec (j : ℕ) (ha : 504 ≤ j) (hb : j ≤ 511) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0502_eq entries0503_eq entries0504_eq entries0505_eq entries0506_eq
      fourth0504
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0503_eq entries0504_eq entries0505_eq entries0506_eq entries0507_eq
      fourth0505
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0504_eq entries0505_eq entries0506_eq entries0507_eq entries0508_eq
      fourth0506
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0505_eq entries0506_eq entries0507_eq entries0508_eq entries0509_eq
      fourth0507
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0506_eq entries0507_eq entries0508_eq entries0509_eq entries0510_eq
      fourth0508
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0507_eq entries0508_eq entries0509_eq entries0510_eq entries0511_eq
      fourth0509
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0508_eq entries0509_eq entries0510_eq entries0511_eq entries0512_eq
      fourth0510
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0509_eq entries0510_eq entries0511_eq entries0512_eq entries0513_eq
      fourth0511

end NavierStokes.Nonuniqueness.Exact.November.Strain
