/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries126
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries127
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries128
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth119

/-!
# The rows 1016 to 1023 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1016` to `1023` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1016` to `fourth1023` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth127_spec` (one example): `fourthTest j` passes for the rows `1016` to `1023`.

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

/-- The tests of the fourth differences of the row `1016` pass on the stored numbers of the
rows `1014`, `1015`, `1016`, `1017`, `1018`. -/
theorem fourth1016 :
    fourthInner entries1014 entries1015 entries1016 entries1017 entries1018 = true := by
  cega

/-- The tests of the fourth differences of the row `1017` pass on the stored numbers of the
rows `1015`, `1016`, `1017`, `1018`, `1019`. -/
theorem fourth1017 :
    fourthInner entries1015 entries1016 entries1017 entries1018 entries1019 = true := by
  cega

/-- The tests of the fourth differences of the row `1018` pass on the stored numbers of the
rows `1016`, `1017`, `1018`, `1019`, `1020`. -/
theorem fourth1018 :
    fourthInner entries1016 entries1017 entries1018 entries1019 entries1020 = true := by
  cega

/-- The tests of the fourth differences of the row `1019` pass on the stored numbers of the
rows `1017`, `1018`, `1019`, `1020`, `1021`. -/
theorem fourth1019 :
    fourthInner entries1017 entries1018 entries1019 entries1020 entries1021 = true := by
  cega

/-- The tests of the fourth differences of the row `1020` pass on the stored numbers of the
rows `1018`, `1019`, `1020`, `1021`, `1022`. -/
theorem fourth1020 :
    fourthInner entries1018 entries1019 entries1020 entries1021 entries1022 = true := by
  cega

/-- The tests of the fourth differences of the row `1021` pass on the stored numbers of the
rows `1019`, `1020`, `1021`, `1022`, `1023`. -/
theorem fourth1021 :
    fourthInner entries1019 entries1020 entries1021 entries1022 entries1023 = true := by
  cega

/-- The tests of the fourth differences of the row `1022` pass on the stored numbers of the
rows `1020`, `1021`, `1022`, `1023`, `1024`. -/
theorem fourth1022 :
    fourthInner entries1020 entries1021 entries1022 entries1023 entries1024 = true := by
  cega

/-- The tests of the fourth differences of the row `1023` pass on the stored numbers of the
rows `1021`, `1022`, `1023`, `1024`, `1025`. -/
theorem fourth1023 :
    fourthInner entries1021 entries1022 entries1023 entries1024 entries1025 = true := by
  cega

/-- The test `fourthTest j` passes for `1016 ≤ j ≤ 1023`. -/
theorem fourth127_spec (j : ℕ) (ha : 1016 ≤ j) (hb : j ≤ 1023) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1014_eq entries1015_eq entries1016_eq entries1017_eq entries1018_eq
      fourth1016
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1015_eq entries1016_eq entries1017_eq entries1018_eq entries1019_eq
      fourth1017
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1016_eq entries1017_eq entries1018_eq entries1019_eq entries1020_eq
      fourth1018
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1017_eq entries1018_eq entries1019_eq entries1020_eq entries1021_eq
      fourth1019
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1018_eq entries1019_eq entries1020_eq entries1021_eq entries1022_eq
      fourth1020
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1019_eq entries1020_eq entries1021_eq entries1022_eq entries1023_eq
      fourth1021
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1020_eq entries1021_eq entries1022_eq entries1023_eq entries1024_eq
      fourth1022
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1021_eq entries1022_eq entries1023_eq entries1024_eq entries1025_eq
      fourth1023

end NavierStokes.Nonuniqueness.Exact.November.Strain
