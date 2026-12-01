/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries038
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries039
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries040
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth031

/-!
# The rows 312 to 319 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `312` to `319` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0312` to `fourth0319` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth039_spec` (one example): `fourthTest j` passes for the rows `312` to `319`.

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

/-- The tests of the fourth differences of the row `312` pass on the stored numbers of the
rows `310`, `311`, `312`, `313`, `314`. -/
theorem fourth0312 :
    fourthInner entries0310 entries0311 entries0312 entries0313 entries0314 = true := by
  cega

/-- The tests of the fourth differences of the row `313` pass on the stored numbers of the
rows `311`, `312`, `313`, `314`, `315`. -/
theorem fourth0313 :
    fourthInner entries0311 entries0312 entries0313 entries0314 entries0315 = true := by
  cega

/-- The tests of the fourth differences of the row `314` pass on the stored numbers of the
rows `312`, `313`, `314`, `315`, `316`. -/
theorem fourth0314 :
    fourthInner entries0312 entries0313 entries0314 entries0315 entries0316 = true := by
  cega

/-- The tests of the fourth differences of the row `315` pass on the stored numbers of the
rows `313`, `314`, `315`, `316`, `317`. -/
theorem fourth0315 :
    fourthInner entries0313 entries0314 entries0315 entries0316 entries0317 = true := by
  cega

/-- The tests of the fourth differences of the row `316` pass on the stored numbers of the
rows `314`, `315`, `316`, `317`, `318`. -/
theorem fourth0316 :
    fourthInner entries0314 entries0315 entries0316 entries0317 entries0318 = true := by
  cega

/-- The tests of the fourth differences of the row `317` pass on the stored numbers of the
rows `315`, `316`, `317`, `318`, `319`. -/
theorem fourth0317 :
    fourthInner entries0315 entries0316 entries0317 entries0318 entries0319 = true := by
  cega

/-- The tests of the fourth differences of the row `318` pass on the stored numbers of the
rows `316`, `317`, `318`, `319`, `320`. -/
theorem fourth0318 :
    fourthInner entries0316 entries0317 entries0318 entries0319 entries0320 = true := by
  cega

/-- The tests of the fourth differences of the row `319` pass on the stored numbers of the
rows `317`, `318`, `319`, `320`, `321`. -/
theorem fourth0319 :
    fourthInner entries0317 entries0318 entries0319 entries0320 entries0321 = true := by
  cega

/-- The test `fourthTest j` passes for `312 ≤ j ≤ 319`. -/
theorem fourth039_spec (j : ℕ) (ha : 312 ≤ j) (hb : j ≤ 319) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0310_eq entries0311_eq entries0312_eq entries0313_eq entries0314_eq
      fourth0312
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0311_eq entries0312_eq entries0313_eq entries0314_eq entries0315_eq
      fourth0313
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0312_eq entries0313_eq entries0314_eq entries0315_eq entries0316_eq
      fourth0314
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0313_eq entries0314_eq entries0315_eq entries0316_eq entries0317_eq
      fourth0315
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0314_eq entries0315_eq entries0316_eq entries0317_eq entries0318_eq
      fourth0316
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0315_eq entries0316_eq entries0317_eq entries0318_eq entries0319_eq
      fourth0317
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0316_eq entries0317_eq entries0318_eq entries0319_eq entries0320_eq
      fourth0318
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0317_eq entries0318_eq entries0319_eq entries0320_eq entries0321_eq
      fourth0319

end NavierStokes.Nonuniqueness.Exact.November.Strain
