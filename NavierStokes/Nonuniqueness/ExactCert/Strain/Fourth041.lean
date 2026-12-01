/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries040
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries041
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries042
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth033

/-!
# The rows 328 to 335 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `328` to `335` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0328` to `fourth0335` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth041_spec` (one example): `fourthTest j` passes for the rows `328` to `335`.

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

/-- The tests of the fourth differences of the row `328` pass on the stored numbers of the
rows `326`, `327`, `328`, `329`, `330`. -/
theorem fourth0328 :
    fourthInner entries0326 entries0327 entries0328 entries0329 entries0330 = true := by
  cega

/-- The tests of the fourth differences of the row `329` pass on the stored numbers of the
rows `327`, `328`, `329`, `330`, `331`. -/
theorem fourth0329 :
    fourthInner entries0327 entries0328 entries0329 entries0330 entries0331 = true := by
  cega

/-- The tests of the fourth differences of the row `330` pass on the stored numbers of the
rows `328`, `329`, `330`, `331`, `332`. -/
theorem fourth0330 :
    fourthInner entries0328 entries0329 entries0330 entries0331 entries0332 = true := by
  cega

/-- The tests of the fourth differences of the row `331` pass on the stored numbers of the
rows `329`, `330`, `331`, `332`, `333`. -/
theorem fourth0331 :
    fourthInner entries0329 entries0330 entries0331 entries0332 entries0333 = true := by
  cega

/-- The tests of the fourth differences of the row `332` pass on the stored numbers of the
rows `330`, `331`, `332`, `333`, `334`. -/
theorem fourth0332 :
    fourthInner entries0330 entries0331 entries0332 entries0333 entries0334 = true := by
  cega

/-- The tests of the fourth differences of the row `333` pass on the stored numbers of the
rows `331`, `332`, `333`, `334`, `335`. -/
theorem fourth0333 :
    fourthInner entries0331 entries0332 entries0333 entries0334 entries0335 = true := by
  cega

/-- The tests of the fourth differences of the row `334` pass on the stored numbers of the
rows `332`, `333`, `334`, `335`, `336`. -/
theorem fourth0334 :
    fourthInner entries0332 entries0333 entries0334 entries0335 entries0336 = true := by
  cega

/-- The tests of the fourth differences of the row `335` pass on the stored numbers of the
rows `333`, `334`, `335`, `336`, `337`. -/
theorem fourth0335 :
    fourthInner entries0333 entries0334 entries0335 entries0336 entries0337 = true := by
  cega

/-- The test `fourthTest j` passes for `328 ≤ j ≤ 335`. -/
theorem fourth041_spec (j : ℕ) (ha : 328 ≤ j) (hb : j ≤ 335) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0326_eq entries0327_eq entries0328_eq entries0329_eq entries0330_eq
      fourth0328
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0327_eq entries0328_eq entries0329_eq entries0330_eq entries0331_eq
      fourth0329
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0328_eq entries0329_eq entries0330_eq entries0331_eq entries0332_eq
      fourth0330
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0329_eq entries0330_eq entries0331_eq entries0332_eq entries0333_eq
      fourth0331
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0330_eq entries0331_eq entries0332_eq entries0333_eq entries0334_eq
      fourth0332
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0331_eq entries0332_eq entries0333_eq entries0334_eq entries0335_eq
      fourth0333
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0332_eq entries0333_eq entries0334_eq entries0335_eq entries0336_eq
      fourth0334
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0333_eq entries0334_eq entries0335_eq entries0336_eq entries0337_eq
      fourth0335

end NavierStokes.Nonuniqueness.Exact.November.Strain
