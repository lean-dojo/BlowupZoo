/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries125
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries126
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries127
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth118

/-!
# The rows 1008 to 1015 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1008` to `1015` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1008` to `fourth1015` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth126_spec` (one example): `fourthTest j` passes for the rows `1008` to `1015`.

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

/-- The tests of the fourth differences of the row `1008` pass on the stored numbers of the
rows `1006`, `1007`, `1008`, `1009`, `1010`. -/
theorem fourth1008 :
    fourthInner entries1006 entries1007 entries1008 entries1009 entries1010 = true := by
  cega

/-- The tests of the fourth differences of the row `1009` pass on the stored numbers of the
rows `1007`, `1008`, `1009`, `1010`, `1011`. -/
theorem fourth1009 :
    fourthInner entries1007 entries1008 entries1009 entries1010 entries1011 = true := by
  cega

/-- The tests of the fourth differences of the row `1010` pass on the stored numbers of the
rows `1008`, `1009`, `1010`, `1011`, `1012`. -/
theorem fourth1010 :
    fourthInner entries1008 entries1009 entries1010 entries1011 entries1012 = true := by
  cega

/-- The tests of the fourth differences of the row `1011` pass on the stored numbers of the
rows `1009`, `1010`, `1011`, `1012`, `1013`. -/
theorem fourth1011 :
    fourthInner entries1009 entries1010 entries1011 entries1012 entries1013 = true := by
  cega

/-- The tests of the fourth differences of the row `1012` pass on the stored numbers of the
rows `1010`, `1011`, `1012`, `1013`, `1014`. -/
theorem fourth1012 :
    fourthInner entries1010 entries1011 entries1012 entries1013 entries1014 = true := by
  cega

/-- The tests of the fourth differences of the row `1013` pass on the stored numbers of the
rows `1011`, `1012`, `1013`, `1014`, `1015`. -/
theorem fourth1013 :
    fourthInner entries1011 entries1012 entries1013 entries1014 entries1015 = true := by
  cega

/-- The tests of the fourth differences of the row `1014` pass on the stored numbers of the
rows `1012`, `1013`, `1014`, `1015`, `1016`. -/
theorem fourth1014 :
    fourthInner entries1012 entries1013 entries1014 entries1015 entries1016 = true := by
  cega

/-- The tests of the fourth differences of the row `1015` pass on the stored numbers of the
rows `1013`, `1014`, `1015`, `1016`, `1017`. -/
theorem fourth1015 :
    fourthInner entries1013 entries1014 entries1015 entries1016 entries1017 = true := by
  cega

/-- The test `fourthTest j` passes for `1008 ≤ j ≤ 1015`. -/
theorem fourth126_spec (j : ℕ) (ha : 1008 ≤ j) (hb : j ≤ 1015) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1006_eq entries1007_eq entries1008_eq entries1009_eq entries1010_eq
      fourth1008
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1007_eq entries1008_eq entries1009_eq entries1010_eq entries1011_eq
      fourth1009
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1008_eq entries1009_eq entries1010_eq entries1011_eq entries1012_eq
      fourth1010
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1009_eq entries1010_eq entries1011_eq entries1012_eq entries1013_eq
      fourth1011
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1010_eq entries1011_eq entries1012_eq entries1013_eq entries1014_eq
      fourth1012
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1011_eq entries1012_eq entries1013_eq entries1014_eq entries1015_eq
      fourth1013
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1012_eq entries1013_eq entries1014_eq entries1015_eq entries1016_eq
      fourth1014
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1013_eq entries1014_eq entries1015_eq entries1016_eq entries1017_eq
      fourth1015

end NavierStokes.Nonuniqueness.Exact.November.Strain
