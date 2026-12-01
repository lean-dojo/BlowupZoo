/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries014
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries015
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries016
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth007

/-!
# The rows 120 to 127 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `120` to `127` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0120` to `fourth0127` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth015_spec` (one example): `fourthTest j` passes for the rows `120` to `127`.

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

/-- The tests of the fourth differences of the row `120` pass on the stored numbers of the
rows `118`, `119`, `120`, `121`, `122`. -/
theorem fourth0120 :
    fourthInner entries0118 entries0119 entries0120 entries0121 entries0122 = true := by
  cega

/-- The tests of the fourth differences of the row `121` pass on the stored numbers of the
rows `119`, `120`, `121`, `122`, `123`. -/
theorem fourth0121 :
    fourthInner entries0119 entries0120 entries0121 entries0122 entries0123 = true := by
  cega

/-- The tests of the fourth differences of the row `122` pass on the stored numbers of the
rows `120`, `121`, `122`, `123`, `124`. -/
theorem fourth0122 :
    fourthInner entries0120 entries0121 entries0122 entries0123 entries0124 = true := by
  cega

/-- The tests of the fourth differences of the row `123` pass on the stored numbers of the
rows `121`, `122`, `123`, `124`, `125`. -/
theorem fourth0123 :
    fourthInner entries0121 entries0122 entries0123 entries0124 entries0125 = true := by
  cega

/-- The tests of the fourth differences of the row `124` pass on the stored numbers of the
rows `122`, `123`, `124`, `125`, `126`. -/
theorem fourth0124 :
    fourthInner entries0122 entries0123 entries0124 entries0125 entries0126 = true := by
  cega

/-- The tests of the fourth differences of the row `125` pass on the stored numbers of the
rows `123`, `124`, `125`, `126`, `127`. -/
theorem fourth0125 :
    fourthInner entries0123 entries0124 entries0125 entries0126 entries0127 = true := by
  cega

/-- The tests of the fourth differences of the row `126` pass on the stored numbers of the
rows `124`, `125`, `126`, `127`, `128`. -/
theorem fourth0126 :
    fourthInner entries0124 entries0125 entries0126 entries0127 entries0128 = true := by
  cega

/-- The tests of the fourth differences of the row `127` pass on the stored numbers of the
rows `125`, `126`, `127`, `128`, `129`. -/
theorem fourth0127 :
    fourthInner entries0125 entries0126 entries0127 entries0128 entries0129 = true := by
  cega

/-- The test `fourthTest j` passes for `120 ≤ j ≤ 127`. -/
theorem fourth015_spec (j : ℕ) (ha : 120 ≤ j) (hb : j ≤ 127) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0118_eq entries0119_eq entries0120_eq entries0121_eq entries0122_eq
      fourth0120
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0119_eq entries0120_eq entries0121_eq entries0122_eq entries0123_eq
      fourth0121
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0120_eq entries0121_eq entries0122_eq entries0123_eq entries0124_eq
      fourth0122
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0121_eq entries0122_eq entries0123_eq entries0124_eq entries0125_eq
      fourth0123
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0122_eq entries0123_eq entries0124_eq entries0125_eq entries0126_eq
      fourth0124
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0123_eq entries0124_eq entries0125_eq entries0126_eq entries0127_eq
      fourth0125
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0124_eq entries0125_eq entries0126_eq entries0127_eq entries0128_eq
      fourth0126
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0125_eq entries0126_eq entries0127_eq entries0128_eq entries0129_eq
      fourth0127

end NavierStokes.Nonuniqueness.Exact.November.Strain
