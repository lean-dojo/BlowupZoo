/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries114
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries115
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries116
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth107

/-!
# The rows 920 to 927 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `920` to `927` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0920` to `fourth0927` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth115_spec` (one example): `fourthTest j` passes for the rows `920` to `927`.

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

/-- The tests of the fourth differences of the row `920` pass on the stored numbers of the
rows `918`, `919`, `920`, `921`, `922`. -/
theorem fourth0920 :
    fourthInner entries0918 entries0919 entries0920 entries0921 entries0922 = true := by
  cega

/-- The tests of the fourth differences of the row `921` pass on the stored numbers of the
rows `919`, `920`, `921`, `922`, `923`. -/
theorem fourth0921 :
    fourthInner entries0919 entries0920 entries0921 entries0922 entries0923 = true := by
  cega

/-- The tests of the fourth differences of the row `922` pass on the stored numbers of the
rows `920`, `921`, `922`, `923`, `924`. -/
theorem fourth0922 :
    fourthInner entries0920 entries0921 entries0922 entries0923 entries0924 = true := by
  cega

/-- The tests of the fourth differences of the row `923` pass on the stored numbers of the
rows `921`, `922`, `923`, `924`, `925`. -/
theorem fourth0923 :
    fourthInner entries0921 entries0922 entries0923 entries0924 entries0925 = true := by
  cega

/-- The tests of the fourth differences of the row `924` pass on the stored numbers of the
rows `922`, `923`, `924`, `925`, `926`. -/
theorem fourth0924 :
    fourthInner entries0922 entries0923 entries0924 entries0925 entries0926 = true := by
  cega

/-- The tests of the fourth differences of the row `925` pass on the stored numbers of the
rows `923`, `924`, `925`, `926`, `927`. -/
theorem fourth0925 :
    fourthInner entries0923 entries0924 entries0925 entries0926 entries0927 = true := by
  cega

/-- The tests of the fourth differences of the row `926` pass on the stored numbers of the
rows `924`, `925`, `926`, `927`, `928`. -/
theorem fourth0926 :
    fourthInner entries0924 entries0925 entries0926 entries0927 entries0928 = true := by
  cega

/-- The tests of the fourth differences of the row `927` pass on the stored numbers of the
rows `925`, `926`, `927`, `928`, `929`. -/
theorem fourth0927 :
    fourthInner entries0925 entries0926 entries0927 entries0928 entries0929 = true := by
  cega

/-- The test `fourthTest j` passes for `920 ≤ j ≤ 927`. -/
theorem fourth115_spec (j : ℕ) (ha : 920 ≤ j) (hb : j ≤ 927) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0918_eq entries0919_eq entries0920_eq entries0921_eq entries0922_eq
      fourth0920
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0919_eq entries0920_eq entries0921_eq entries0922_eq entries0923_eq
      fourth0921
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0920_eq entries0921_eq entries0922_eq entries0923_eq entries0924_eq
      fourth0922
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0921_eq entries0922_eq entries0923_eq entries0924_eq entries0925_eq
      fourth0923
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0922_eq entries0923_eq entries0924_eq entries0925_eq entries0926_eq
      fourth0924
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0923_eq entries0924_eq entries0925_eq entries0926_eq entries0927_eq
      fourth0925
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0924_eq entries0925_eq entries0926_eq entries0927_eq entries0928_eq
      fourth0926
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0925_eq entries0926_eq entries0927_eq entries0928_eq entries0929_eq
      fourth0927

end NavierStokes.Nonuniqueness.Exact.November.Strain
