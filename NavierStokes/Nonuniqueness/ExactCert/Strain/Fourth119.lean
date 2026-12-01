/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries118
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries119
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries120
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth111

/-!
# The rows 952 to 959 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `952` to `959` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0952` to `fourth0959` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth119_spec` (one example): `fourthTest j` passes for the rows `952` to `959`.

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

/-- The tests of the fourth differences of the row `952` pass on the stored numbers of the
rows `950`, `951`, `952`, `953`, `954`. -/
theorem fourth0952 :
    fourthInner entries0950 entries0951 entries0952 entries0953 entries0954 = true := by
  cega

/-- The tests of the fourth differences of the row `953` pass on the stored numbers of the
rows `951`, `952`, `953`, `954`, `955`. -/
theorem fourth0953 :
    fourthInner entries0951 entries0952 entries0953 entries0954 entries0955 = true := by
  cega

/-- The tests of the fourth differences of the row `954` pass on the stored numbers of the
rows `952`, `953`, `954`, `955`, `956`. -/
theorem fourth0954 :
    fourthInner entries0952 entries0953 entries0954 entries0955 entries0956 = true := by
  cega

/-- The tests of the fourth differences of the row `955` pass on the stored numbers of the
rows `953`, `954`, `955`, `956`, `957`. -/
theorem fourth0955 :
    fourthInner entries0953 entries0954 entries0955 entries0956 entries0957 = true := by
  cega

/-- The tests of the fourth differences of the row `956` pass on the stored numbers of the
rows `954`, `955`, `956`, `957`, `958`. -/
theorem fourth0956 :
    fourthInner entries0954 entries0955 entries0956 entries0957 entries0958 = true := by
  cega

/-- The tests of the fourth differences of the row `957` pass on the stored numbers of the
rows `955`, `956`, `957`, `958`, `959`. -/
theorem fourth0957 :
    fourthInner entries0955 entries0956 entries0957 entries0958 entries0959 = true := by
  cega

/-- The tests of the fourth differences of the row `958` pass on the stored numbers of the
rows `956`, `957`, `958`, `959`, `960`. -/
theorem fourth0958 :
    fourthInner entries0956 entries0957 entries0958 entries0959 entries0960 = true := by
  cega

/-- The tests of the fourth differences of the row `959` pass on the stored numbers of the
rows `957`, `958`, `959`, `960`, `961`. -/
theorem fourth0959 :
    fourthInner entries0957 entries0958 entries0959 entries0960 entries0961 = true := by
  cega

/-- The test `fourthTest j` passes for `952 ≤ j ≤ 959`. -/
theorem fourth119_spec (j : ℕ) (ha : 952 ≤ j) (hb : j ≤ 959) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0950_eq entries0951_eq entries0952_eq entries0953_eq entries0954_eq
      fourth0952
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0951_eq entries0952_eq entries0953_eq entries0954_eq entries0955_eq
      fourth0953
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0952_eq entries0953_eq entries0954_eq entries0955_eq entries0956_eq
      fourth0954
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0953_eq entries0954_eq entries0955_eq entries0956_eq entries0957_eq
      fourth0955
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0954_eq entries0955_eq entries0956_eq entries0957_eq entries0958_eq
      fourth0956
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0955_eq entries0956_eq entries0957_eq entries0958_eq entries0959_eq
      fourth0957
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0956_eq entries0957_eq entries0958_eq entries0959_eq entries0960_eq
      fourth0958
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0957_eq entries0958_eq entries0959_eq entries0960_eq entries0961_eq
      fourth0959

end NavierStokes.Nonuniqueness.Exact.November.Strain
