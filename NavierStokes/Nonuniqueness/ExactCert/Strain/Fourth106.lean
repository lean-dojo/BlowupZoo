/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries105
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries106
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries107
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth098

/-!
# The rows 848 to 855 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `848` to `855` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0848` to `fourth0855` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth106_spec` (one example): `fourthTest j` passes for the rows `848` to `855`.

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

/-- The tests of the fourth differences of the row `848` pass on the stored numbers of the
rows `846`, `847`, `848`, `849`, `850`. -/
theorem fourth0848 :
    fourthInner entries0846 entries0847 entries0848 entries0849 entries0850 = true := by
  cega

/-- The tests of the fourth differences of the row `849` pass on the stored numbers of the
rows `847`, `848`, `849`, `850`, `851`. -/
theorem fourth0849 :
    fourthInner entries0847 entries0848 entries0849 entries0850 entries0851 = true := by
  cega

/-- The tests of the fourth differences of the row `850` pass on the stored numbers of the
rows `848`, `849`, `850`, `851`, `852`. -/
theorem fourth0850 :
    fourthInner entries0848 entries0849 entries0850 entries0851 entries0852 = true := by
  cega

/-- The tests of the fourth differences of the row `851` pass on the stored numbers of the
rows `849`, `850`, `851`, `852`, `853`. -/
theorem fourth0851 :
    fourthInner entries0849 entries0850 entries0851 entries0852 entries0853 = true := by
  cega

/-- The tests of the fourth differences of the row `852` pass on the stored numbers of the
rows `850`, `851`, `852`, `853`, `854`. -/
theorem fourth0852 :
    fourthInner entries0850 entries0851 entries0852 entries0853 entries0854 = true := by
  cega

/-- The tests of the fourth differences of the row `853` pass on the stored numbers of the
rows `851`, `852`, `853`, `854`, `855`. -/
theorem fourth0853 :
    fourthInner entries0851 entries0852 entries0853 entries0854 entries0855 = true := by
  cega

/-- The tests of the fourth differences of the row `854` pass on the stored numbers of the
rows `852`, `853`, `854`, `855`, `856`. -/
theorem fourth0854 :
    fourthInner entries0852 entries0853 entries0854 entries0855 entries0856 = true := by
  cega

/-- The tests of the fourth differences of the row `855` pass on the stored numbers of the
rows `853`, `854`, `855`, `856`, `857`. -/
theorem fourth0855 :
    fourthInner entries0853 entries0854 entries0855 entries0856 entries0857 = true := by
  cega

/-- The test `fourthTest j` passes for `848 ≤ j ≤ 855`. -/
theorem fourth106_spec (j : ℕ) (ha : 848 ≤ j) (hb : j ≤ 855) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0846_eq entries0847_eq entries0848_eq entries0849_eq entries0850_eq
      fourth0848
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0847_eq entries0848_eq entries0849_eq entries0850_eq entries0851_eq
      fourth0849
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0848_eq entries0849_eq entries0850_eq entries0851_eq entries0852_eq
      fourth0850
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0849_eq entries0850_eq entries0851_eq entries0852_eq entries0853_eq
      fourth0851
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0850_eq entries0851_eq entries0852_eq entries0853_eq entries0854_eq
      fourth0852
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0851_eq entries0852_eq entries0853_eq entries0854_eq entries0855_eq
      fourth0853
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0852_eq entries0853_eq entries0854_eq entries0855_eq entries0856_eq
      fourth0854
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0853_eq entries0854_eq entries0855_eq entries0856_eq entries0857_eq
      fourth0855

end NavierStokes.Nonuniqueness.Exact.November.Strain
