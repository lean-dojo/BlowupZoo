/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries013
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries014
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries015
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth006

/-!
# The rows 112 to 119 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `112` to `119` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0112` to `fourth0119` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth014_spec` (one example): `fourthTest j` passes for the rows `112` to `119`.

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

/-- The tests of the fourth differences of the row `112` pass on the stored numbers of the
rows `110`, `111`, `112`, `113`, `114`. -/
theorem fourth0112 :
    fourthInner entries0110 entries0111 entries0112 entries0113 entries0114 = true := by
  cega

/-- The tests of the fourth differences of the row `113` pass on the stored numbers of the
rows `111`, `112`, `113`, `114`, `115`. -/
theorem fourth0113 :
    fourthInner entries0111 entries0112 entries0113 entries0114 entries0115 = true := by
  cega

/-- The tests of the fourth differences of the row `114` pass on the stored numbers of the
rows `112`, `113`, `114`, `115`, `116`. -/
theorem fourth0114 :
    fourthInner entries0112 entries0113 entries0114 entries0115 entries0116 = true := by
  cega

/-- The tests of the fourth differences of the row `115` pass on the stored numbers of the
rows `113`, `114`, `115`, `116`, `117`. -/
theorem fourth0115 :
    fourthInner entries0113 entries0114 entries0115 entries0116 entries0117 = true := by
  cega

/-- The tests of the fourth differences of the row `116` pass on the stored numbers of the
rows `114`, `115`, `116`, `117`, `118`. -/
theorem fourth0116 :
    fourthInner entries0114 entries0115 entries0116 entries0117 entries0118 = true := by
  cega

/-- The tests of the fourth differences of the row `117` pass on the stored numbers of the
rows `115`, `116`, `117`, `118`, `119`. -/
theorem fourth0117 :
    fourthInner entries0115 entries0116 entries0117 entries0118 entries0119 = true := by
  cega

/-- The tests of the fourth differences of the row `118` pass on the stored numbers of the
rows `116`, `117`, `118`, `119`, `120`. -/
theorem fourth0118 :
    fourthInner entries0116 entries0117 entries0118 entries0119 entries0120 = true := by
  cega

/-- The tests of the fourth differences of the row `119` pass on the stored numbers of the
rows `117`, `118`, `119`, `120`, `121`. -/
theorem fourth0119 :
    fourthInner entries0117 entries0118 entries0119 entries0120 entries0121 = true := by
  cega

/-- The test `fourthTest j` passes for `112 ≤ j ≤ 119`. -/
theorem fourth014_spec (j : ℕ) (ha : 112 ≤ j) (hb : j ≤ 119) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0110_eq entries0111_eq entries0112_eq entries0113_eq entries0114_eq
      fourth0112
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0111_eq entries0112_eq entries0113_eq entries0114_eq entries0115_eq
      fourth0113
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0112_eq entries0113_eq entries0114_eq entries0115_eq entries0116_eq
      fourth0114
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0113_eq entries0114_eq entries0115_eq entries0116_eq entries0117_eq
      fourth0115
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0114_eq entries0115_eq entries0116_eq entries0117_eq entries0118_eq
      fourth0116
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0115_eq entries0116_eq entries0117_eq entries0118_eq entries0119_eq
      fourth0117
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0116_eq entries0117_eq entries0118_eq entries0119_eq entries0120_eq
      fourth0118
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0117_eq entries0118_eq entries0119_eq entries0120_eq entries0121_eq
      fourth0119

end NavierStokes.Nonuniqueness.Exact.November.Strain
