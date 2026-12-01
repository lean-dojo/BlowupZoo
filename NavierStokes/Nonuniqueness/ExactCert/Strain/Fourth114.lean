/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries113
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries114
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries115
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth106

/-!
# The rows 912 to 919 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `912` to `919` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0912` to `fourth0919` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth114_spec` (one example): `fourthTest j` passes for the rows `912` to `919`.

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

/-- The tests of the fourth differences of the row `912` pass on the stored numbers of the
rows `910`, `911`, `912`, `913`, `914`. -/
theorem fourth0912 :
    fourthInner entries0910 entries0911 entries0912 entries0913 entries0914 = true := by
  cega

/-- The tests of the fourth differences of the row `913` pass on the stored numbers of the
rows `911`, `912`, `913`, `914`, `915`. -/
theorem fourth0913 :
    fourthInner entries0911 entries0912 entries0913 entries0914 entries0915 = true := by
  cega

/-- The tests of the fourth differences of the row `914` pass on the stored numbers of the
rows `912`, `913`, `914`, `915`, `916`. -/
theorem fourth0914 :
    fourthInner entries0912 entries0913 entries0914 entries0915 entries0916 = true := by
  cega

/-- The tests of the fourth differences of the row `915` pass on the stored numbers of the
rows `913`, `914`, `915`, `916`, `917`. -/
theorem fourth0915 :
    fourthInner entries0913 entries0914 entries0915 entries0916 entries0917 = true := by
  cega

/-- The tests of the fourth differences of the row `916` pass on the stored numbers of the
rows `914`, `915`, `916`, `917`, `918`. -/
theorem fourth0916 :
    fourthInner entries0914 entries0915 entries0916 entries0917 entries0918 = true := by
  cega

/-- The tests of the fourth differences of the row `917` pass on the stored numbers of the
rows `915`, `916`, `917`, `918`, `919`. -/
theorem fourth0917 :
    fourthInner entries0915 entries0916 entries0917 entries0918 entries0919 = true := by
  cega

/-- The tests of the fourth differences of the row `918` pass on the stored numbers of the
rows `916`, `917`, `918`, `919`, `920`. -/
theorem fourth0918 :
    fourthInner entries0916 entries0917 entries0918 entries0919 entries0920 = true := by
  cega

/-- The tests of the fourth differences of the row `919` pass on the stored numbers of the
rows `917`, `918`, `919`, `920`, `921`. -/
theorem fourth0919 :
    fourthInner entries0917 entries0918 entries0919 entries0920 entries0921 = true := by
  cega

/-- The test `fourthTest j` passes for `912 ≤ j ≤ 919`. -/
theorem fourth114_spec (j : ℕ) (ha : 912 ≤ j) (hb : j ≤ 919) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0910_eq entries0911_eq entries0912_eq entries0913_eq entries0914_eq
      fourth0912
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0911_eq entries0912_eq entries0913_eq entries0914_eq entries0915_eq
      fourth0913
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0912_eq entries0913_eq entries0914_eq entries0915_eq entries0916_eq
      fourth0914
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0913_eq entries0914_eq entries0915_eq entries0916_eq entries0917_eq
      fourth0915
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0914_eq entries0915_eq entries0916_eq entries0917_eq entries0918_eq
      fourth0916
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0915_eq entries0916_eq entries0917_eq entries0918_eq entries0919_eq
      fourth0917
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0916_eq entries0917_eq entries0918_eq entries0919_eq entries0920_eq
      fourth0918
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0917_eq entries0918_eq entries0919_eq entries0920_eq entries0921_eq
      fourth0919

end NavierStokes.Nonuniqueness.Exact.November.Strain
