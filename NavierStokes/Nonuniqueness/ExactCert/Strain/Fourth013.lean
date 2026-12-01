/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries012
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries013
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries014
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth005

/-!
# The rows 104 to 111 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `104` to `111` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0104` to `fourth0111` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth013_spec` (one example): `fourthTest j` passes for the rows `104` to `111`.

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

/-- The tests of the fourth differences of the row `104` pass on the stored numbers of the
rows `102`, `103`, `104`, `105`, `106`. -/
theorem fourth0104 :
    fourthInner entries0102 entries0103 entries0104 entries0105 entries0106 = true := by
  cega

/-- The tests of the fourth differences of the row `105` pass on the stored numbers of the
rows `103`, `104`, `105`, `106`, `107`. -/
theorem fourth0105 :
    fourthInner entries0103 entries0104 entries0105 entries0106 entries0107 = true := by
  cega

/-- The tests of the fourth differences of the row `106` pass on the stored numbers of the
rows `104`, `105`, `106`, `107`, `108`. -/
theorem fourth0106 :
    fourthInner entries0104 entries0105 entries0106 entries0107 entries0108 = true := by
  cega

/-- The tests of the fourth differences of the row `107` pass on the stored numbers of the
rows `105`, `106`, `107`, `108`, `109`. -/
theorem fourth0107 :
    fourthInner entries0105 entries0106 entries0107 entries0108 entries0109 = true := by
  cega

/-- The tests of the fourth differences of the row `108` pass on the stored numbers of the
rows `106`, `107`, `108`, `109`, `110`. -/
theorem fourth0108 :
    fourthInner entries0106 entries0107 entries0108 entries0109 entries0110 = true := by
  cega

/-- The tests of the fourth differences of the row `109` pass on the stored numbers of the
rows `107`, `108`, `109`, `110`, `111`. -/
theorem fourth0109 :
    fourthInner entries0107 entries0108 entries0109 entries0110 entries0111 = true := by
  cega

/-- The tests of the fourth differences of the row `110` pass on the stored numbers of the
rows `108`, `109`, `110`, `111`, `112`. -/
theorem fourth0110 :
    fourthInner entries0108 entries0109 entries0110 entries0111 entries0112 = true := by
  cega

/-- The tests of the fourth differences of the row `111` pass on the stored numbers of the
rows `109`, `110`, `111`, `112`, `113`. -/
theorem fourth0111 :
    fourthInner entries0109 entries0110 entries0111 entries0112 entries0113 = true := by
  cega

/-- The test `fourthTest j` passes for `104 ≤ j ≤ 111`. -/
theorem fourth013_spec (j : ℕ) (ha : 104 ≤ j) (hb : j ≤ 111) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0102_eq entries0103_eq entries0104_eq entries0105_eq entries0106_eq
      fourth0104
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0103_eq entries0104_eq entries0105_eq entries0106_eq entries0107_eq
      fourth0105
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0104_eq entries0105_eq entries0106_eq entries0107_eq entries0108_eq
      fourth0106
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0105_eq entries0106_eq entries0107_eq entries0108_eq entries0109_eq
      fourth0107
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0106_eq entries0107_eq entries0108_eq entries0109_eq entries0110_eq
      fourth0108
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0107_eq entries0108_eq entries0109_eq entries0110_eq entries0111_eq
      fourth0109
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0108_eq entries0109_eq entries0110_eq entries0111_eq entries0112_eq
      fourth0110
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0109_eq entries0110_eq entries0111_eq entries0112_eq entries0113_eq
      fourth0111

end NavierStokes.Nonuniqueness.Exact.November.Strain
