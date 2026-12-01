/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries034
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries035
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries036
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth027

/-!
# The rows 280 to 287 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `280` to `287` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0280` to `fourth0287` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth035_spec` (one example): `fourthTest j` passes for the rows `280` to `287`.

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

/-- The tests of the fourth differences of the row `280` pass on the stored numbers of the
rows `278`, `279`, `280`, `281`, `282`. -/
theorem fourth0280 :
    fourthInner entries0278 entries0279 entries0280 entries0281 entries0282 = true := by
  cega

/-- The tests of the fourth differences of the row `281` pass on the stored numbers of the
rows `279`, `280`, `281`, `282`, `283`. -/
theorem fourth0281 :
    fourthInner entries0279 entries0280 entries0281 entries0282 entries0283 = true := by
  cega

/-- The tests of the fourth differences of the row `282` pass on the stored numbers of the
rows `280`, `281`, `282`, `283`, `284`. -/
theorem fourth0282 :
    fourthInner entries0280 entries0281 entries0282 entries0283 entries0284 = true := by
  cega

/-- The tests of the fourth differences of the row `283` pass on the stored numbers of the
rows `281`, `282`, `283`, `284`, `285`. -/
theorem fourth0283 :
    fourthInner entries0281 entries0282 entries0283 entries0284 entries0285 = true := by
  cega

/-- The tests of the fourth differences of the row `284` pass on the stored numbers of the
rows `282`, `283`, `284`, `285`, `286`. -/
theorem fourth0284 :
    fourthInner entries0282 entries0283 entries0284 entries0285 entries0286 = true := by
  cega

/-- The tests of the fourth differences of the row `285` pass on the stored numbers of the
rows `283`, `284`, `285`, `286`, `287`. -/
theorem fourth0285 :
    fourthInner entries0283 entries0284 entries0285 entries0286 entries0287 = true := by
  cega

/-- The tests of the fourth differences of the row `286` pass on the stored numbers of the
rows `284`, `285`, `286`, `287`, `288`. -/
theorem fourth0286 :
    fourthInner entries0284 entries0285 entries0286 entries0287 entries0288 = true := by
  cega

/-- The tests of the fourth differences of the row `287` pass on the stored numbers of the
rows `285`, `286`, `287`, `288`, `289`. -/
theorem fourth0287 :
    fourthInner entries0285 entries0286 entries0287 entries0288 entries0289 = true := by
  cega

/-- The test `fourthTest j` passes for `280 ≤ j ≤ 287`. -/
theorem fourth035_spec (j : ℕ) (ha : 280 ≤ j) (hb : j ≤ 287) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0278_eq entries0279_eq entries0280_eq entries0281_eq entries0282_eq
      fourth0280
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0279_eq entries0280_eq entries0281_eq entries0282_eq entries0283_eq
      fourth0281
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0280_eq entries0281_eq entries0282_eq entries0283_eq entries0284_eq
      fourth0282
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0281_eq entries0282_eq entries0283_eq entries0284_eq entries0285_eq
      fourth0283
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0282_eq entries0283_eq entries0284_eq entries0285_eq entries0286_eq
      fourth0284
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0283_eq entries0284_eq entries0285_eq entries0286_eq entries0287_eq
      fourth0285
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0284_eq entries0285_eq entries0286_eq entries0287_eq entries0288_eq
      fourth0286
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0285_eq entries0286_eq entries0287_eq entries0288_eq entries0289_eq
      fourth0287

end NavierStokes.Nonuniqueness.Exact.November.Strain
