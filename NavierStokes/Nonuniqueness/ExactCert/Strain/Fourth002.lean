/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries001
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries002
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries003
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes

/-!
# The rows 16 to 23 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `16` to `23` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row.

## Main results

* `fourth0016` to `fourth0023` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth002_spec` (one example): `fourthTest j` passes for the rows `16` to `23`.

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

/-- The tests of the fourth differences of the row `16` pass on the stored numbers of the
rows `14`, `15`, `16`, `17`, `18`. -/
theorem fourth0016 :
    fourthInner entries0014 entries0015 entries0016 entries0017 entries0018 = true := by
  cega

/-- The tests of the fourth differences of the row `17` pass on the stored numbers of the
rows `15`, `16`, `17`, `18`, `19`. -/
theorem fourth0017 :
    fourthInner entries0015 entries0016 entries0017 entries0018 entries0019 = true := by
  cega

/-- The tests of the fourth differences of the row `18` pass on the stored numbers of the
rows `16`, `17`, `18`, `19`, `20`. -/
theorem fourth0018 :
    fourthInner entries0016 entries0017 entries0018 entries0019 entries0020 = true := by
  cega

/-- The tests of the fourth differences of the row `19` pass on the stored numbers of the
rows `17`, `18`, `19`, `20`, `21`. -/
theorem fourth0019 :
    fourthInner entries0017 entries0018 entries0019 entries0020 entries0021 = true := by
  cega

/-- The tests of the fourth differences of the row `20` pass on the stored numbers of the
rows `18`, `19`, `20`, `21`, `22`. -/
theorem fourth0020 :
    fourthInner entries0018 entries0019 entries0020 entries0021 entries0022 = true := by
  cega

/-- The tests of the fourth differences of the row `21` pass on the stored numbers of the
rows `19`, `20`, `21`, `22`, `23`. -/
theorem fourth0021 :
    fourthInner entries0019 entries0020 entries0021 entries0022 entries0023 = true := by
  cega

/-- The tests of the fourth differences of the row `22` pass on the stored numbers of the
rows `20`, `21`, `22`, `23`, `24`. -/
theorem fourth0022 :
    fourthInner entries0020 entries0021 entries0022 entries0023 entries0024 = true := by
  cega

/-- The tests of the fourth differences of the row `23` pass on the stored numbers of the
rows `21`, `22`, `23`, `24`, `25`. -/
theorem fourth0023 :
    fourthInner entries0021 entries0022 entries0023 entries0024 entries0025 = true := by
  cega

/-- The test `fourthTest j` passes for `16 ≤ j ≤ 23`. -/
theorem fourth002_spec (j : ℕ) (ha : 16 ≤ j) (hb : j ≤ 23) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0014_eq entries0015_eq entries0016_eq entries0017_eq entries0018_eq
      fourth0016
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0015_eq entries0016_eq entries0017_eq entries0018_eq entries0019_eq
      fourth0017
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0016_eq entries0017_eq entries0018_eq entries0019_eq entries0020_eq
      fourth0018
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0017_eq entries0018_eq entries0019_eq entries0020_eq entries0021_eq
      fourth0019
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0018_eq entries0019_eq entries0020_eq entries0021_eq entries0022_eq
      fourth0020
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0019_eq entries0020_eq entries0021_eq entries0022_eq entries0023_eq
      fourth0021
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0020_eq entries0021_eq entries0022_eq entries0023_eq entries0024_eq
      fourth0022
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0021_eq entries0022_eq entries0023_eq entries0024_eq entries0025_eq
      fourth0023

end NavierStokes.Nonuniqueness.Exact.November.Strain
