/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries028
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries029
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries030
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth021

/-!
# The rows 232 to 239 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `232` to `239` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0232` to `fourth0239` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth029_spec` (one example): `fourthTest j` passes for the rows `232` to `239`.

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

/-- The tests of the fourth differences of the row `232` pass on the stored numbers of the
rows `230`, `231`, `232`, `233`, `234`. -/
theorem fourth0232 :
    fourthInner entries0230 entries0231 entries0232 entries0233 entries0234 = true := by
  cega

/-- The tests of the fourth differences of the row `233` pass on the stored numbers of the
rows `231`, `232`, `233`, `234`, `235`. -/
theorem fourth0233 :
    fourthInner entries0231 entries0232 entries0233 entries0234 entries0235 = true := by
  cega

/-- The tests of the fourth differences of the row `234` pass on the stored numbers of the
rows `232`, `233`, `234`, `235`, `236`. -/
theorem fourth0234 :
    fourthInner entries0232 entries0233 entries0234 entries0235 entries0236 = true := by
  cega

/-- The tests of the fourth differences of the row `235` pass on the stored numbers of the
rows `233`, `234`, `235`, `236`, `237`. -/
theorem fourth0235 :
    fourthInner entries0233 entries0234 entries0235 entries0236 entries0237 = true := by
  cega

/-- The tests of the fourth differences of the row `236` pass on the stored numbers of the
rows `234`, `235`, `236`, `237`, `238`. -/
theorem fourth0236 :
    fourthInner entries0234 entries0235 entries0236 entries0237 entries0238 = true := by
  cega

/-- The tests of the fourth differences of the row `237` pass on the stored numbers of the
rows `235`, `236`, `237`, `238`, `239`. -/
theorem fourth0237 :
    fourthInner entries0235 entries0236 entries0237 entries0238 entries0239 = true := by
  cega

/-- The tests of the fourth differences of the row `238` pass on the stored numbers of the
rows `236`, `237`, `238`, `239`, `240`. -/
theorem fourth0238 :
    fourthInner entries0236 entries0237 entries0238 entries0239 entries0240 = true := by
  cega

/-- The tests of the fourth differences of the row `239` pass on the stored numbers of the
rows `237`, `238`, `239`, `240`, `241`. -/
theorem fourth0239 :
    fourthInner entries0237 entries0238 entries0239 entries0240 entries0241 = true := by
  cega

/-- The test `fourthTest j` passes for `232 ≤ j ≤ 239`. -/
theorem fourth029_spec (j : ℕ) (ha : 232 ≤ j) (hb : j ≤ 239) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0230_eq entries0231_eq entries0232_eq entries0233_eq entries0234_eq
      fourth0232
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0231_eq entries0232_eq entries0233_eq entries0234_eq entries0235_eq
      fourth0233
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0232_eq entries0233_eq entries0234_eq entries0235_eq entries0236_eq
      fourth0234
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0233_eq entries0234_eq entries0235_eq entries0236_eq entries0237_eq
      fourth0235
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0234_eq entries0235_eq entries0236_eq entries0237_eq entries0238_eq
      fourth0236
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0235_eq entries0236_eq entries0237_eq entries0238_eq entries0239_eq
      fourth0237
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0236_eq entries0237_eq entries0238_eq entries0239_eq entries0240_eq
      fourth0238
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0237_eq entries0238_eq entries0239_eq entries0240_eq entries0241_eq
      fourth0239

end NavierStokes.Nonuniqueness.Exact.November.Strain
