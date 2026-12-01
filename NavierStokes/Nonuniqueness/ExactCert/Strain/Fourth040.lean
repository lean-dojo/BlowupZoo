/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries039
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries040
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries041
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth032

/-!
# The rows 320 to 327 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `320` to `327` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0320` to `fourth0327` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth040_spec` (one example): `fourthTest j` passes for the rows `320` to `327`.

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

/-- The tests of the fourth differences of the row `320` pass on the stored numbers of the
rows `318`, `319`, `320`, `321`, `322`. -/
theorem fourth0320 :
    fourthInner entries0318 entries0319 entries0320 entries0321 entries0322 = true := by
  cega

/-- The tests of the fourth differences of the row `321` pass on the stored numbers of the
rows `319`, `320`, `321`, `322`, `323`. -/
theorem fourth0321 :
    fourthInner entries0319 entries0320 entries0321 entries0322 entries0323 = true := by
  cega

/-- The tests of the fourth differences of the row `322` pass on the stored numbers of the
rows `320`, `321`, `322`, `323`, `324`. -/
theorem fourth0322 :
    fourthInner entries0320 entries0321 entries0322 entries0323 entries0324 = true := by
  cega

/-- The tests of the fourth differences of the row `323` pass on the stored numbers of the
rows `321`, `322`, `323`, `324`, `325`. -/
theorem fourth0323 :
    fourthInner entries0321 entries0322 entries0323 entries0324 entries0325 = true := by
  cega

/-- The tests of the fourth differences of the row `324` pass on the stored numbers of the
rows `322`, `323`, `324`, `325`, `326`. -/
theorem fourth0324 :
    fourthInner entries0322 entries0323 entries0324 entries0325 entries0326 = true := by
  cega

/-- The tests of the fourth differences of the row `325` pass on the stored numbers of the
rows `323`, `324`, `325`, `326`, `327`. -/
theorem fourth0325 :
    fourthInner entries0323 entries0324 entries0325 entries0326 entries0327 = true := by
  cega

/-- The tests of the fourth differences of the row `326` pass on the stored numbers of the
rows `324`, `325`, `326`, `327`, `328`. -/
theorem fourth0326 :
    fourthInner entries0324 entries0325 entries0326 entries0327 entries0328 = true := by
  cega

/-- The tests of the fourth differences of the row `327` pass on the stored numbers of the
rows `325`, `326`, `327`, `328`, `329`. -/
theorem fourth0327 :
    fourthInner entries0325 entries0326 entries0327 entries0328 entries0329 = true := by
  cega

/-- The test `fourthTest j` passes for `320 ≤ j ≤ 327`. -/
theorem fourth040_spec (j : ℕ) (ha : 320 ≤ j) (hb : j ≤ 327) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0318_eq entries0319_eq entries0320_eq entries0321_eq entries0322_eq
      fourth0320
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0319_eq entries0320_eq entries0321_eq entries0322_eq entries0323_eq
      fourth0321
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0320_eq entries0321_eq entries0322_eq entries0323_eq entries0324_eq
      fourth0322
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0321_eq entries0322_eq entries0323_eq entries0324_eq entries0325_eq
      fourth0323
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0322_eq entries0323_eq entries0324_eq entries0325_eq entries0326_eq
      fourth0324
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0323_eq entries0324_eq entries0325_eq entries0326_eq entries0327_eq
      fourth0325
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0324_eq entries0325_eq entries0326_eq entries0327_eq entries0328_eq
      fourth0326
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0325_eq entries0326_eq entries0327_eq entries0328_eq entries0329_eq
      fourth0327

end NavierStokes.Nonuniqueness.Exact.November.Strain
