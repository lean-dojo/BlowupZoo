/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries025
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries026
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries027
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth018

/-!
# The rows 208 to 215 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `208` to `215` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0208` to `fourth0215` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth026_spec` (one example): `fourthTest j` passes for the rows `208` to `215`.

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

/-- The tests of the fourth differences of the row `208` pass on the stored numbers of the
rows `206`, `207`, `208`, `209`, `210`. -/
theorem fourth0208 :
    fourthInner entries0206 entries0207 entries0208 entries0209 entries0210 = true := by
  cega

/-- The tests of the fourth differences of the row `209` pass on the stored numbers of the
rows `207`, `208`, `209`, `210`, `211`. -/
theorem fourth0209 :
    fourthInner entries0207 entries0208 entries0209 entries0210 entries0211 = true := by
  cega

/-- The tests of the fourth differences of the row `210` pass on the stored numbers of the
rows `208`, `209`, `210`, `211`, `212`. -/
theorem fourth0210 :
    fourthInner entries0208 entries0209 entries0210 entries0211 entries0212 = true := by
  cega

/-- The tests of the fourth differences of the row `211` pass on the stored numbers of the
rows `209`, `210`, `211`, `212`, `213`. -/
theorem fourth0211 :
    fourthInner entries0209 entries0210 entries0211 entries0212 entries0213 = true := by
  cega

/-- The tests of the fourth differences of the row `212` pass on the stored numbers of the
rows `210`, `211`, `212`, `213`, `214`. -/
theorem fourth0212 :
    fourthInner entries0210 entries0211 entries0212 entries0213 entries0214 = true := by
  cega

/-- The tests of the fourth differences of the row `213` pass on the stored numbers of the
rows `211`, `212`, `213`, `214`, `215`. -/
theorem fourth0213 :
    fourthInner entries0211 entries0212 entries0213 entries0214 entries0215 = true := by
  cega

/-- The tests of the fourth differences of the row `214` pass on the stored numbers of the
rows `212`, `213`, `214`, `215`, `216`. -/
theorem fourth0214 :
    fourthInner entries0212 entries0213 entries0214 entries0215 entries0216 = true := by
  cega

/-- The tests of the fourth differences of the row `215` pass on the stored numbers of the
rows `213`, `214`, `215`, `216`, `217`. -/
theorem fourth0215 :
    fourthInner entries0213 entries0214 entries0215 entries0216 entries0217 = true := by
  cega

/-- The test `fourthTest j` passes for `208 ≤ j ≤ 215`. -/
theorem fourth026_spec (j : ℕ) (ha : 208 ≤ j) (hb : j ≤ 215) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0206_eq entries0207_eq entries0208_eq entries0209_eq entries0210_eq
      fourth0208
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0207_eq entries0208_eq entries0209_eq entries0210_eq entries0211_eq
      fourth0209
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0208_eq entries0209_eq entries0210_eq entries0211_eq entries0212_eq
      fourth0210
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0209_eq entries0210_eq entries0211_eq entries0212_eq entries0213_eq
      fourth0211
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0210_eq entries0211_eq entries0212_eq entries0213_eq entries0214_eq
      fourth0212
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0211_eq entries0212_eq entries0213_eq entries0214_eq entries0215_eq
      fourth0213
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0212_eq entries0213_eq entries0214_eq entries0215_eq entries0216_eq
      fourth0214
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0213_eq entries0214_eq entries0215_eq entries0216_eq entries0217_eq
      fourth0215

end NavierStokes.Nonuniqueness.Exact.November.Strain
