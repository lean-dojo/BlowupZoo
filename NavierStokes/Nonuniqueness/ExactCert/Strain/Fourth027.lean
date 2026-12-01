/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries026
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries027
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries028
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth019

/-!
# The rows 216 to 223 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `216` to `223` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0216` to `fourth0223` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth027_spec` (one example): `fourthTest j` passes for the rows `216` to `223`.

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

/-- The tests of the fourth differences of the row `216` pass on the stored numbers of the
rows `214`, `215`, `216`, `217`, `218`. -/
theorem fourth0216 :
    fourthInner entries0214 entries0215 entries0216 entries0217 entries0218 = true := by
  cega

/-- The tests of the fourth differences of the row `217` pass on the stored numbers of the
rows `215`, `216`, `217`, `218`, `219`. -/
theorem fourth0217 :
    fourthInner entries0215 entries0216 entries0217 entries0218 entries0219 = true := by
  cega

/-- The tests of the fourth differences of the row `218` pass on the stored numbers of the
rows `216`, `217`, `218`, `219`, `220`. -/
theorem fourth0218 :
    fourthInner entries0216 entries0217 entries0218 entries0219 entries0220 = true := by
  cega

/-- The tests of the fourth differences of the row `219` pass on the stored numbers of the
rows `217`, `218`, `219`, `220`, `221`. -/
theorem fourth0219 :
    fourthInner entries0217 entries0218 entries0219 entries0220 entries0221 = true := by
  cega

/-- The tests of the fourth differences of the row `220` pass on the stored numbers of the
rows `218`, `219`, `220`, `221`, `222`. -/
theorem fourth0220 :
    fourthInner entries0218 entries0219 entries0220 entries0221 entries0222 = true := by
  cega

/-- The tests of the fourth differences of the row `221` pass on the stored numbers of the
rows `219`, `220`, `221`, `222`, `223`. -/
theorem fourth0221 :
    fourthInner entries0219 entries0220 entries0221 entries0222 entries0223 = true := by
  cega

/-- The tests of the fourth differences of the row `222` pass on the stored numbers of the
rows `220`, `221`, `222`, `223`, `224`. -/
theorem fourth0222 :
    fourthInner entries0220 entries0221 entries0222 entries0223 entries0224 = true := by
  cega

/-- The tests of the fourth differences of the row `223` pass on the stored numbers of the
rows `221`, `222`, `223`, `224`, `225`. -/
theorem fourth0223 :
    fourthInner entries0221 entries0222 entries0223 entries0224 entries0225 = true := by
  cega

/-- The test `fourthTest j` passes for `216 ≤ j ≤ 223`. -/
theorem fourth027_spec (j : ℕ) (ha : 216 ≤ j) (hb : j ≤ 223) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0214_eq entries0215_eq entries0216_eq entries0217_eq entries0218_eq
      fourth0216
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0215_eq entries0216_eq entries0217_eq entries0218_eq entries0219_eq
      fourth0217
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0216_eq entries0217_eq entries0218_eq entries0219_eq entries0220_eq
      fourth0218
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0217_eq entries0218_eq entries0219_eq entries0220_eq entries0221_eq
      fourth0219
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0218_eq entries0219_eq entries0220_eq entries0221_eq entries0222_eq
      fourth0220
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0219_eq entries0220_eq entries0221_eq entries0222_eq entries0223_eq
      fourth0221
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0220_eq entries0221_eq entries0222_eq entries0223_eq entries0224_eq
      fourth0222
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0221_eq entries0222_eq entries0223_eq entries0224_eq entries0225_eq
      fourth0223

end NavierStokes.Nonuniqueness.Exact.November.Strain
