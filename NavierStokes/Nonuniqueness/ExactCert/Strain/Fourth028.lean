/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries027
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries028
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries029
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth020

/-!
# The rows 224 to 231 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `224` to `231` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0224` to `fourth0231` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth028_spec` (one example): `fourthTest j` passes for the rows `224` to `231`.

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

/-- The tests of the fourth differences of the row `224` pass on the stored numbers of the
rows `222`, `223`, `224`, `225`, `226`. -/
theorem fourth0224 :
    fourthInner entries0222 entries0223 entries0224 entries0225 entries0226 = true := by
  cega

/-- The tests of the fourth differences of the row `225` pass on the stored numbers of the
rows `223`, `224`, `225`, `226`, `227`. -/
theorem fourth0225 :
    fourthInner entries0223 entries0224 entries0225 entries0226 entries0227 = true := by
  cega

/-- The tests of the fourth differences of the row `226` pass on the stored numbers of the
rows `224`, `225`, `226`, `227`, `228`. -/
theorem fourth0226 :
    fourthInner entries0224 entries0225 entries0226 entries0227 entries0228 = true := by
  cega

/-- The tests of the fourth differences of the row `227` pass on the stored numbers of the
rows `225`, `226`, `227`, `228`, `229`. -/
theorem fourth0227 :
    fourthInner entries0225 entries0226 entries0227 entries0228 entries0229 = true := by
  cega

/-- The tests of the fourth differences of the row `228` pass on the stored numbers of the
rows `226`, `227`, `228`, `229`, `230`. -/
theorem fourth0228 :
    fourthInner entries0226 entries0227 entries0228 entries0229 entries0230 = true := by
  cega

/-- The tests of the fourth differences of the row `229` pass on the stored numbers of the
rows `227`, `228`, `229`, `230`, `231`. -/
theorem fourth0229 :
    fourthInner entries0227 entries0228 entries0229 entries0230 entries0231 = true := by
  cega

/-- The tests of the fourth differences of the row `230` pass on the stored numbers of the
rows `228`, `229`, `230`, `231`, `232`. -/
theorem fourth0230 :
    fourthInner entries0228 entries0229 entries0230 entries0231 entries0232 = true := by
  cega

/-- The tests of the fourth differences of the row `231` pass on the stored numbers of the
rows `229`, `230`, `231`, `232`, `233`. -/
theorem fourth0231 :
    fourthInner entries0229 entries0230 entries0231 entries0232 entries0233 = true := by
  cega

/-- The test `fourthTest j` passes for `224 ≤ j ≤ 231`. -/
theorem fourth028_spec (j : ℕ) (ha : 224 ≤ j) (hb : j ≤ 231) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0222_eq entries0223_eq entries0224_eq entries0225_eq entries0226_eq
      fourth0224
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0223_eq entries0224_eq entries0225_eq entries0226_eq entries0227_eq
      fourth0225
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0224_eq entries0225_eq entries0226_eq entries0227_eq entries0228_eq
      fourth0226
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0225_eq entries0226_eq entries0227_eq entries0228_eq entries0229_eq
      fourth0227
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0226_eq entries0227_eq entries0228_eq entries0229_eq entries0230_eq
      fourth0228
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0227_eq entries0228_eq entries0229_eq entries0230_eq entries0231_eq
      fourth0229
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0228_eq entries0229_eq entries0230_eq entries0231_eq entries0232_eq
      fourth0230
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0229_eq entries0230_eq entries0231_eq entries0232_eq entries0233_eq
      fourth0231

end NavierStokes.Nonuniqueness.Exact.November.Strain
