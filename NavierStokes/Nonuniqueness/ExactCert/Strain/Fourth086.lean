/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries085
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries086
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries087
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth078

/-!
# The rows 688 to 695 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `688` to `695` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0688` to `fourth0695` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth086_spec` (one example): `fourthTest j` passes for the rows `688` to `695`.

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

/-- The tests of the fourth differences of the row `688` pass on the stored numbers of the
rows `686`, `687`, `688`, `689`, `690`. -/
theorem fourth0688 :
    fourthInner entries0686 entries0687 entries0688 entries0689 entries0690 = true := by
  cega

/-- The tests of the fourth differences of the row `689` pass on the stored numbers of the
rows `687`, `688`, `689`, `690`, `691`. -/
theorem fourth0689 :
    fourthInner entries0687 entries0688 entries0689 entries0690 entries0691 = true := by
  cega

/-- The tests of the fourth differences of the row `690` pass on the stored numbers of the
rows `688`, `689`, `690`, `691`, `692`. -/
theorem fourth0690 :
    fourthInner entries0688 entries0689 entries0690 entries0691 entries0692 = true := by
  cega

/-- The tests of the fourth differences of the row `691` pass on the stored numbers of the
rows `689`, `690`, `691`, `692`, `693`. -/
theorem fourth0691 :
    fourthInner entries0689 entries0690 entries0691 entries0692 entries0693 = true := by
  cega

/-- The tests of the fourth differences of the row `692` pass on the stored numbers of the
rows `690`, `691`, `692`, `693`, `694`. -/
theorem fourth0692 :
    fourthInner entries0690 entries0691 entries0692 entries0693 entries0694 = true := by
  cega

/-- The tests of the fourth differences of the row `693` pass on the stored numbers of the
rows `691`, `692`, `693`, `694`, `695`. -/
theorem fourth0693 :
    fourthInner entries0691 entries0692 entries0693 entries0694 entries0695 = true := by
  cega

/-- The tests of the fourth differences of the row `694` pass on the stored numbers of the
rows `692`, `693`, `694`, `695`, `696`. -/
theorem fourth0694 :
    fourthInner entries0692 entries0693 entries0694 entries0695 entries0696 = true := by
  cega

/-- The tests of the fourth differences of the row `695` pass on the stored numbers of the
rows `693`, `694`, `695`, `696`, `697`. -/
theorem fourth0695 :
    fourthInner entries0693 entries0694 entries0695 entries0696 entries0697 = true := by
  cega

/-- The test `fourthTest j` passes for `688 ≤ j ≤ 695`. -/
theorem fourth086_spec (j : ℕ) (ha : 688 ≤ j) (hb : j ≤ 695) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0686_eq entries0687_eq entries0688_eq entries0689_eq entries0690_eq
      fourth0688
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0687_eq entries0688_eq entries0689_eq entries0690_eq entries0691_eq
      fourth0689
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0688_eq entries0689_eq entries0690_eq entries0691_eq entries0692_eq
      fourth0690
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0689_eq entries0690_eq entries0691_eq entries0692_eq entries0693_eq
      fourth0691
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0690_eq entries0691_eq entries0692_eq entries0693_eq entries0694_eq
      fourth0692
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0691_eq entries0692_eq entries0693_eq entries0694_eq entries0695_eq
      fourth0693
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0692_eq entries0693_eq entries0694_eq entries0695_eq entries0696_eq
      fourth0694
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0693_eq entries0694_eq entries0695_eq entries0696_eq entries0697_eq
      fourth0695

end NavierStokes.Nonuniqueness.Exact.November.Strain
