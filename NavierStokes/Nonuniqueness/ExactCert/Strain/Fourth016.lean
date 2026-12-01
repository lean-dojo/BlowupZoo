/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries015
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries016
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries017
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth008

/-!
# The rows 128 to 135 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `128` to `135` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0128` to `fourth0135` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth016_spec` (one example): `fourthTest j` passes for the rows `128` to `135`.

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

/-- The tests of the fourth differences of the row `128` pass on the stored numbers of the
rows `126`, `127`, `128`, `129`, `130`. -/
theorem fourth0128 :
    fourthInner entries0126 entries0127 entries0128 entries0129 entries0130 = true := by
  cega

/-- The tests of the fourth differences of the row `129` pass on the stored numbers of the
rows `127`, `128`, `129`, `130`, `131`. -/
theorem fourth0129 :
    fourthInner entries0127 entries0128 entries0129 entries0130 entries0131 = true := by
  cega

/-- The tests of the fourth differences of the row `130` pass on the stored numbers of the
rows `128`, `129`, `130`, `131`, `132`. -/
theorem fourth0130 :
    fourthInner entries0128 entries0129 entries0130 entries0131 entries0132 = true := by
  cega

/-- The tests of the fourth differences of the row `131` pass on the stored numbers of the
rows `129`, `130`, `131`, `132`, `133`. -/
theorem fourth0131 :
    fourthInner entries0129 entries0130 entries0131 entries0132 entries0133 = true := by
  cega

/-- The tests of the fourth differences of the row `132` pass on the stored numbers of the
rows `130`, `131`, `132`, `133`, `134`. -/
theorem fourth0132 :
    fourthInner entries0130 entries0131 entries0132 entries0133 entries0134 = true := by
  cega

/-- The tests of the fourth differences of the row `133` pass on the stored numbers of the
rows `131`, `132`, `133`, `134`, `135`. -/
theorem fourth0133 :
    fourthInner entries0131 entries0132 entries0133 entries0134 entries0135 = true := by
  cega

/-- The tests of the fourth differences of the row `134` pass on the stored numbers of the
rows `132`, `133`, `134`, `135`, `136`. -/
theorem fourth0134 :
    fourthInner entries0132 entries0133 entries0134 entries0135 entries0136 = true := by
  cega

/-- The tests of the fourth differences of the row `135` pass on the stored numbers of the
rows `133`, `134`, `135`, `136`, `137`. -/
theorem fourth0135 :
    fourthInner entries0133 entries0134 entries0135 entries0136 entries0137 = true := by
  cega

/-- The test `fourthTest j` passes for `128 ≤ j ≤ 135`. -/
theorem fourth016_spec (j : ℕ) (ha : 128 ≤ j) (hb : j ≤ 135) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0126_eq entries0127_eq entries0128_eq entries0129_eq entries0130_eq
      fourth0128
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0127_eq entries0128_eq entries0129_eq entries0130_eq entries0131_eq
      fourth0129
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0128_eq entries0129_eq entries0130_eq entries0131_eq entries0132_eq
      fourth0130
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0129_eq entries0130_eq entries0131_eq entries0132_eq entries0133_eq
      fourth0131
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0130_eq entries0131_eq entries0132_eq entries0133_eq entries0134_eq
      fourth0132
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0131_eq entries0132_eq entries0133_eq entries0134_eq entries0135_eq
      fourth0133
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0132_eq entries0133_eq entries0134_eq entries0135_eq entries0136_eq
      fourth0134
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0133_eq entries0134_eq entries0135_eq entries0136_eq entries0137_eq
      fourth0135

end NavierStokes.Nonuniqueness.Exact.November.Strain
