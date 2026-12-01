/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries089
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries090
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries091
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth082

/-!
# The rows 720 to 727 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `720` to `727` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0720` to `fourth0727` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth090_spec` (one example): `fourthTest j` passes for the rows `720` to `727`.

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

/-- The tests of the fourth differences of the row `720` pass on the stored numbers of the
rows `718`, `719`, `720`, `721`, `722`. -/
theorem fourth0720 :
    fourthInner entries0718 entries0719 entries0720 entries0721 entries0722 = true := by
  cega

/-- The tests of the fourth differences of the row `721` pass on the stored numbers of the
rows `719`, `720`, `721`, `722`, `723`. -/
theorem fourth0721 :
    fourthInner entries0719 entries0720 entries0721 entries0722 entries0723 = true := by
  cega

/-- The tests of the fourth differences of the row `722` pass on the stored numbers of the
rows `720`, `721`, `722`, `723`, `724`. -/
theorem fourth0722 :
    fourthInner entries0720 entries0721 entries0722 entries0723 entries0724 = true := by
  cega

/-- The tests of the fourth differences of the row `723` pass on the stored numbers of the
rows `721`, `722`, `723`, `724`, `725`. -/
theorem fourth0723 :
    fourthInner entries0721 entries0722 entries0723 entries0724 entries0725 = true := by
  cega

/-- The tests of the fourth differences of the row `724` pass on the stored numbers of the
rows `722`, `723`, `724`, `725`, `726`. -/
theorem fourth0724 :
    fourthInner entries0722 entries0723 entries0724 entries0725 entries0726 = true := by
  cega

/-- The tests of the fourth differences of the row `725` pass on the stored numbers of the
rows `723`, `724`, `725`, `726`, `727`. -/
theorem fourth0725 :
    fourthInner entries0723 entries0724 entries0725 entries0726 entries0727 = true := by
  cega

/-- The tests of the fourth differences of the row `726` pass on the stored numbers of the
rows `724`, `725`, `726`, `727`, `728`. -/
theorem fourth0726 :
    fourthInner entries0724 entries0725 entries0726 entries0727 entries0728 = true := by
  cega

/-- The tests of the fourth differences of the row `727` pass on the stored numbers of the
rows `725`, `726`, `727`, `728`, `729`. -/
theorem fourth0727 :
    fourthInner entries0725 entries0726 entries0727 entries0728 entries0729 = true := by
  cega

/-- The test `fourthTest j` passes for `720 ≤ j ≤ 727`. -/
theorem fourth090_spec (j : ℕ) (ha : 720 ≤ j) (hb : j ≤ 727) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0718_eq entries0719_eq entries0720_eq entries0721_eq entries0722_eq
      fourth0720
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0719_eq entries0720_eq entries0721_eq entries0722_eq entries0723_eq
      fourth0721
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0720_eq entries0721_eq entries0722_eq entries0723_eq entries0724_eq
      fourth0722
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0721_eq entries0722_eq entries0723_eq entries0724_eq entries0725_eq
      fourth0723
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0722_eq entries0723_eq entries0724_eq entries0725_eq entries0726_eq
      fourth0724
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0723_eq entries0724_eq entries0725_eq entries0726_eq entries0727_eq
      fourth0725
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0724_eq entries0725_eq entries0726_eq entries0727_eq entries0728_eq
      fourth0726
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0725_eq entries0726_eq entries0727_eq entries0728_eq entries0729_eq
      fourth0727

end NavierStokes.Nonuniqueness.Exact.November.Strain
