/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries151
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries152
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries153
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth144

/-!
# The rows 1216 to 1223 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `1216` to `1223` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth1216` to `fourth1223` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth152_spec` (one example): `fourthTest j` passes for the rows `1216` to `1223`.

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

/-- The tests of the fourth differences of the row `1216` pass on the stored numbers of the
rows `1214`, `1215`, `1216`, `1217`, `1218`. -/
theorem fourth1216 :
    fourthInner entries1214 entries1215 entries1216 entries1217 entries1218 = true := by
  cega

/-- The tests of the fourth differences of the row `1217` pass on the stored numbers of the
rows `1215`, `1216`, `1217`, `1218`, `1219`. -/
theorem fourth1217 :
    fourthInner entries1215 entries1216 entries1217 entries1218 entries1219 = true := by
  cega

/-- The tests of the fourth differences of the row `1218` pass on the stored numbers of the
rows `1216`, `1217`, `1218`, `1219`, `1220`. -/
theorem fourth1218 :
    fourthInner entries1216 entries1217 entries1218 entries1219 entries1220 = true := by
  cega

/-- The tests of the fourth differences of the row `1219` pass on the stored numbers of the
rows `1217`, `1218`, `1219`, `1220`, `1221`. -/
theorem fourth1219 :
    fourthInner entries1217 entries1218 entries1219 entries1220 entries1221 = true := by
  cega

/-- The tests of the fourth differences of the row `1220` pass on the stored numbers of the
rows `1218`, `1219`, `1220`, `1221`, `1222`. -/
theorem fourth1220 :
    fourthInner entries1218 entries1219 entries1220 entries1221 entries1222 = true := by
  cega

/-- The tests of the fourth differences of the row `1221` pass on the stored numbers of the
rows `1219`, `1220`, `1221`, `1222`, `1223`. -/
theorem fourth1221 :
    fourthInner entries1219 entries1220 entries1221 entries1222 entries1223 = true := by
  cega

/-- The tests of the fourth differences of the row `1222` pass on the stored numbers of the
rows `1220`, `1221`, `1222`, `1223`, `1224`. -/
theorem fourth1222 :
    fourthInner entries1220 entries1221 entries1222 entries1223 entries1224 = true := by
  cega

/-- The tests of the fourth differences of the row `1223` pass on the stored numbers of the
rows `1221`, `1222`, `1223`, `1224`, `1225`. -/
theorem fourth1223 :
    fourthInner entries1221 entries1222 entries1223 entries1224 entries1225 = true := by
  cega

/-- The test `fourthTest j` passes for `1216 ≤ j ≤ 1223`. -/
theorem fourth152_spec (j : ℕ) (ha : 1216 ≤ j) (hb : j ≤ 1223) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1214_eq entries1215_eq entries1216_eq entries1217_eq entries1218_eq
      fourth1216
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1215_eq entries1216_eq entries1217_eq entries1218_eq entries1219_eq
      fourth1217
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1216_eq entries1217_eq entries1218_eq entries1219_eq entries1220_eq
      fourth1218
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1217_eq entries1218_eq entries1219_eq entries1220_eq entries1221_eq
      fourth1219
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1218_eq entries1219_eq entries1220_eq entries1221_eq entries1222_eq
      fourth1220
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1219_eq entries1220_eq entries1221_eq entries1222_eq entries1223_eq
      fourth1221
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1220_eq entries1221_eq entries1222_eq entries1223_eq entries1224_eq
      fourth1222
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries1221_eq entries1222_eq entries1223_eq entries1224_eq entries1225_eq
      fourth1223

end NavierStokes.Nonuniqueness.Exact.November.Strain
