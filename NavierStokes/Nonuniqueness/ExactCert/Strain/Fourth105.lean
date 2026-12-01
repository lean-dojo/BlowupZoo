/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries104
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries105
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries106
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth097

/-!
# The rows 840 to 847 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `840` to `847` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0840` to `fourth0847` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth105_spec` (one example): `fourthTest j` passes for the rows `840` to `847`.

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

/-- The tests of the fourth differences of the row `840` pass on the stored numbers of the
rows `838`, `839`, `840`, `841`, `842`. -/
theorem fourth0840 :
    fourthInner entries0838 entries0839 entries0840 entries0841 entries0842 = true := by
  cega

/-- The tests of the fourth differences of the row `841` pass on the stored numbers of the
rows `839`, `840`, `841`, `842`, `843`. -/
theorem fourth0841 :
    fourthInner entries0839 entries0840 entries0841 entries0842 entries0843 = true := by
  cega

/-- The tests of the fourth differences of the row `842` pass on the stored numbers of the
rows `840`, `841`, `842`, `843`, `844`. -/
theorem fourth0842 :
    fourthInner entries0840 entries0841 entries0842 entries0843 entries0844 = true := by
  cega

/-- The tests of the fourth differences of the row `843` pass on the stored numbers of the
rows `841`, `842`, `843`, `844`, `845`. -/
theorem fourth0843 :
    fourthInner entries0841 entries0842 entries0843 entries0844 entries0845 = true := by
  cega

/-- The tests of the fourth differences of the row `844` pass on the stored numbers of the
rows `842`, `843`, `844`, `845`, `846`. -/
theorem fourth0844 :
    fourthInner entries0842 entries0843 entries0844 entries0845 entries0846 = true := by
  cega

/-- The tests of the fourth differences of the row `845` pass on the stored numbers of the
rows `843`, `844`, `845`, `846`, `847`. -/
theorem fourth0845 :
    fourthInner entries0843 entries0844 entries0845 entries0846 entries0847 = true := by
  cega

/-- The tests of the fourth differences of the row `846` pass on the stored numbers of the
rows `844`, `845`, `846`, `847`, `848`. -/
theorem fourth0846 :
    fourthInner entries0844 entries0845 entries0846 entries0847 entries0848 = true := by
  cega

/-- The tests of the fourth differences of the row `847` pass on the stored numbers of the
rows `845`, `846`, `847`, `848`, `849`. -/
theorem fourth0847 :
    fourthInner entries0845 entries0846 entries0847 entries0848 entries0849 = true := by
  cega

/-- The test `fourthTest j` passes for `840 ≤ j ≤ 847`. -/
theorem fourth105_spec (j : ℕ) (ha : 840 ≤ j) (hb : j ≤ 847) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0838_eq entries0839_eq entries0840_eq entries0841_eq entries0842_eq
      fourth0840
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0839_eq entries0840_eq entries0841_eq entries0842_eq entries0843_eq
      fourth0841
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0840_eq entries0841_eq entries0842_eq entries0843_eq entries0844_eq
      fourth0842
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0841_eq entries0842_eq entries0843_eq entries0844_eq entries0845_eq
      fourth0843
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0842_eq entries0843_eq entries0844_eq entries0845_eq entries0846_eq
      fourth0844
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0843_eq entries0844_eq entries0845_eq entries0846_eq entries0847_eq
      fourth0845
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0844_eq entries0845_eq entries0846_eq entries0847_eq entries0848_eq
      fourth0846
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0845_eq entries0846_eq entries0847_eq entries0848_eq entries0849_eq
      fourth0847

end NavierStokes.Nonuniqueness.Exact.November.Strain
