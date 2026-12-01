/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries033
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries034
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries035
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth026

/-!
# The rows 272 to 279 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `272` to `279` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0272` to `fourth0279` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth034_spec` (one example): `fourthTest j` passes for the rows `272` to `279`.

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

/-- The tests of the fourth differences of the row `272` pass on the stored numbers of the
rows `270`, `271`, `272`, `273`, `274`. -/
theorem fourth0272 :
    fourthInner entries0270 entries0271 entries0272 entries0273 entries0274 = true := by
  cega

/-- The tests of the fourth differences of the row `273` pass on the stored numbers of the
rows `271`, `272`, `273`, `274`, `275`. -/
theorem fourth0273 :
    fourthInner entries0271 entries0272 entries0273 entries0274 entries0275 = true := by
  cega

/-- The tests of the fourth differences of the row `274` pass on the stored numbers of the
rows `272`, `273`, `274`, `275`, `276`. -/
theorem fourth0274 :
    fourthInner entries0272 entries0273 entries0274 entries0275 entries0276 = true := by
  cega

/-- The tests of the fourth differences of the row `275` pass on the stored numbers of the
rows `273`, `274`, `275`, `276`, `277`. -/
theorem fourth0275 :
    fourthInner entries0273 entries0274 entries0275 entries0276 entries0277 = true := by
  cega

/-- The tests of the fourth differences of the row `276` pass on the stored numbers of the
rows `274`, `275`, `276`, `277`, `278`. -/
theorem fourth0276 :
    fourthInner entries0274 entries0275 entries0276 entries0277 entries0278 = true := by
  cega

/-- The tests of the fourth differences of the row `277` pass on the stored numbers of the
rows `275`, `276`, `277`, `278`, `279`. -/
theorem fourth0277 :
    fourthInner entries0275 entries0276 entries0277 entries0278 entries0279 = true := by
  cega

/-- The tests of the fourth differences of the row `278` pass on the stored numbers of the
rows `276`, `277`, `278`, `279`, `280`. -/
theorem fourth0278 :
    fourthInner entries0276 entries0277 entries0278 entries0279 entries0280 = true := by
  cega

/-- The tests of the fourth differences of the row `279` pass on the stored numbers of the
rows `277`, `278`, `279`, `280`, `281`. -/
theorem fourth0279 :
    fourthInner entries0277 entries0278 entries0279 entries0280 entries0281 = true := by
  cega

/-- The test `fourthTest j` passes for `272 ≤ j ≤ 279`. -/
theorem fourth034_spec (j : ℕ) (ha : 272 ≤ j) (hb : j ≤ 279) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0270_eq entries0271_eq entries0272_eq entries0273_eq entries0274_eq
      fourth0272
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0271_eq entries0272_eq entries0273_eq entries0274_eq entries0275_eq
      fourth0273
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0272_eq entries0273_eq entries0274_eq entries0275_eq entries0276_eq
      fourth0274
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0273_eq entries0274_eq entries0275_eq entries0276_eq entries0277_eq
      fourth0275
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0274_eq entries0275_eq entries0276_eq entries0277_eq entries0278_eq
      fourth0276
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0275_eq entries0276_eq entries0277_eq entries0278_eq entries0279_eq
      fourth0277
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0276_eq entries0277_eq entries0278_eq entries0279_eq entries0280_eq
      fourth0278
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0277_eq entries0278_eq entries0279_eq entries0280_eq entries0281_eq
      fourth0279

end NavierStokes.Nonuniqueness.Exact.November.Strain
