/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries042
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries043
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries044
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth035

/-!
# The rows 344 to 351 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `344` to `351` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0344` to `fourth0351` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth043_spec` (one example): `fourthTest j` passes for the rows `344` to `351`.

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

/-- The tests of the fourth differences of the row `344` pass on the stored numbers of the
rows `342`, `343`, `344`, `345`, `346`. -/
theorem fourth0344 :
    fourthInner entries0342 entries0343 entries0344 entries0345 entries0346 = true := by
  cega

/-- The tests of the fourth differences of the row `345` pass on the stored numbers of the
rows `343`, `344`, `345`, `346`, `347`. -/
theorem fourth0345 :
    fourthInner entries0343 entries0344 entries0345 entries0346 entries0347 = true := by
  cega

/-- The tests of the fourth differences of the row `346` pass on the stored numbers of the
rows `344`, `345`, `346`, `347`, `348`. -/
theorem fourth0346 :
    fourthInner entries0344 entries0345 entries0346 entries0347 entries0348 = true := by
  cega

/-- The tests of the fourth differences of the row `347` pass on the stored numbers of the
rows `345`, `346`, `347`, `348`, `349`. -/
theorem fourth0347 :
    fourthInner entries0345 entries0346 entries0347 entries0348 entries0349 = true := by
  cega

/-- The tests of the fourth differences of the row `348` pass on the stored numbers of the
rows `346`, `347`, `348`, `349`, `350`. -/
theorem fourth0348 :
    fourthInner entries0346 entries0347 entries0348 entries0349 entries0350 = true := by
  cega

/-- The tests of the fourth differences of the row `349` pass on the stored numbers of the
rows `347`, `348`, `349`, `350`, `351`. -/
theorem fourth0349 :
    fourthInner entries0347 entries0348 entries0349 entries0350 entries0351 = true := by
  cega

/-- The tests of the fourth differences of the row `350` pass on the stored numbers of the
rows `348`, `349`, `350`, `351`, `352`. -/
theorem fourth0350 :
    fourthInner entries0348 entries0349 entries0350 entries0351 entries0352 = true := by
  cega

/-- The tests of the fourth differences of the row `351` pass on the stored numbers of the
rows `349`, `350`, `351`, `352`, `353`. -/
theorem fourth0351 :
    fourthInner entries0349 entries0350 entries0351 entries0352 entries0353 = true := by
  cega

/-- The test `fourthTest j` passes for `344 ≤ j ≤ 351`. -/
theorem fourth043_spec (j : ℕ) (ha : 344 ≤ j) (hb : j ≤ 351) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0342_eq entries0343_eq entries0344_eq entries0345_eq entries0346_eq
      fourth0344
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0343_eq entries0344_eq entries0345_eq entries0346_eq entries0347_eq
      fourth0345
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0344_eq entries0345_eq entries0346_eq entries0347_eq entries0348_eq
      fourth0346
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0345_eq entries0346_eq entries0347_eq entries0348_eq entries0349_eq
      fourth0347
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0346_eq entries0347_eq entries0348_eq entries0349_eq entries0350_eq
      fourth0348
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0347_eq entries0348_eq entries0349_eq entries0350_eq entries0351_eq
      fourth0349
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0348_eq entries0349_eq entries0350_eq entries0351_eq entries0352_eq
      fourth0350
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0349_eq entries0350_eq entries0351_eq entries0352_eq entries0353_eq
      fourth0351

end NavierStokes.Nonuniqueness.Exact.November.Strain
