/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries090
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries091
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries092
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth083

/-!
# The rows 728 to 735 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `728` to `735` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0728` to `fourth0735` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth091_spec` (one example): `fourthTest j` passes for the rows `728` to `735`.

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

/-- The tests of the fourth differences of the row `728` pass on the stored numbers of the
rows `726`, `727`, `728`, `729`, `730`. -/
theorem fourth0728 :
    fourthInner entries0726 entries0727 entries0728 entries0729 entries0730 = true := by
  cega

/-- The tests of the fourth differences of the row `729` pass on the stored numbers of the
rows `727`, `728`, `729`, `730`, `731`. -/
theorem fourth0729 :
    fourthInner entries0727 entries0728 entries0729 entries0730 entries0731 = true := by
  cega

/-- The tests of the fourth differences of the row `730` pass on the stored numbers of the
rows `728`, `729`, `730`, `731`, `732`. -/
theorem fourth0730 :
    fourthInner entries0728 entries0729 entries0730 entries0731 entries0732 = true := by
  cega

/-- The tests of the fourth differences of the row `731` pass on the stored numbers of the
rows `729`, `730`, `731`, `732`, `733`. -/
theorem fourth0731 :
    fourthInner entries0729 entries0730 entries0731 entries0732 entries0733 = true := by
  cega

/-- The tests of the fourth differences of the row `732` pass on the stored numbers of the
rows `730`, `731`, `732`, `733`, `734`. -/
theorem fourth0732 :
    fourthInner entries0730 entries0731 entries0732 entries0733 entries0734 = true := by
  cega

/-- The tests of the fourth differences of the row `733` pass on the stored numbers of the
rows `731`, `732`, `733`, `734`, `735`. -/
theorem fourth0733 :
    fourthInner entries0731 entries0732 entries0733 entries0734 entries0735 = true := by
  cega

/-- The tests of the fourth differences of the row `734` pass on the stored numbers of the
rows `732`, `733`, `734`, `735`, `736`. -/
theorem fourth0734 :
    fourthInner entries0732 entries0733 entries0734 entries0735 entries0736 = true := by
  cega

/-- The tests of the fourth differences of the row `735` pass on the stored numbers of the
rows `733`, `734`, `735`, `736`, `737`. -/
theorem fourth0735 :
    fourthInner entries0733 entries0734 entries0735 entries0736 entries0737 = true := by
  cega

/-- The test `fourthTest j` passes for `728 ≤ j ≤ 735`. -/
theorem fourth091_spec (j : ℕ) (ha : 728 ≤ j) (hb : j ≤ 735) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0726_eq entries0727_eq entries0728_eq entries0729_eq entries0730_eq
      fourth0728
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0727_eq entries0728_eq entries0729_eq entries0730_eq entries0731_eq
      fourth0729
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0728_eq entries0729_eq entries0730_eq entries0731_eq entries0732_eq
      fourth0730
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0729_eq entries0730_eq entries0731_eq entries0732_eq entries0733_eq
      fourth0731
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0730_eq entries0731_eq entries0732_eq entries0733_eq entries0734_eq
      fourth0732
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0731_eq entries0732_eq entries0733_eq entries0734_eq entries0735_eq
      fourth0733
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0732_eq entries0733_eq entries0734_eq entries0735_eq entries0736_eq
      fourth0734
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0733_eq entries0734_eq entries0735_eq entries0736_eq entries0737_eq
      fourth0735

end NavierStokes.Nonuniqueness.Exact.November.Strain
