/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries019
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries020
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries021
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth012

/-!
# The rows 160 to 167 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `160` to `167` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0160` to `fourth0167` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth020_spec` (one example): `fourthTest j` passes for the rows `160` to `167`.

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

/-- The tests of the fourth differences of the row `160` pass on the stored numbers of the
rows `158`, `159`, `160`, `161`, `162`. -/
theorem fourth0160 :
    fourthInner entries0158 entries0159 entries0160 entries0161 entries0162 = true := by
  cega

/-- The tests of the fourth differences of the row `161` pass on the stored numbers of the
rows `159`, `160`, `161`, `162`, `163`. -/
theorem fourth0161 :
    fourthInner entries0159 entries0160 entries0161 entries0162 entries0163 = true := by
  cega

/-- The tests of the fourth differences of the row `162` pass on the stored numbers of the
rows `160`, `161`, `162`, `163`, `164`. -/
theorem fourth0162 :
    fourthInner entries0160 entries0161 entries0162 entries0163 entries0164 = true := by
  cega

/-- The tests of the fourth differences of the row `163` pass on the stored numbers of the
rows `161`, `162`, `163`, `164`, `165`. -/
theorem fourth0163 :
    fourthInner entries0161 entries0162 entries0163 entries0164 entries0165 = true := by
  cega

/-- The tests of the fourth differences of the row `164` pass on the stored numbers of the
rows `162`, `163`, `164`, `165`, `166`. -/
theorem fourth0164 :
    fourthInner entries0162 entries0163 entries0164 entries0165 entries0166 = true := by
  cega

/-- The tests of the fourth differences of the row `165` pass on the stored numbers of the
rows `163`, `164`, `165`, `166`, `167`. -/
theorem fourth0165 :
    fourthInner entries0163 entries0164 entries0165 entries0166 entries0167 = true := by
  cega

/-- The tests of the fourth differences of the row `166` pass on the stored numbers of the
rows `164`, `165`, `166`, `167`, `168`. -/
theorem fourth0166 :
    fourthInner entries0164 entries0165 entries0166 entries0167 entries0168 = true := by
  cega

/-- The tests of the fourth differences of the row `167` pass on the stored numbers of the
rows `165`, `166`, `167`, `168`, `169`. -/
theorem fourth0167 :
    fourthInner entries0165 entries0166 entries0167 entries0168 entries0169 = true := by
  cega

/-- The test `fourthTest j` passes for `160 ≤ j ≤ 167`. -/
theorem fourth020_spec (j : ℕ) (ha : 160 ≤ j) (hb : j ≤ 167) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0158_eq entries0159_eq entries0160_eq entries0161_eq entries0162_eq
      fourth0160
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0159_eq entries0160_eq entries0161_eq entries0162_eq entries0163_eq
      fourth0161
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0160_eq entries0161_eq entries0162_eq entries0163_eq entries0164_eq
      fourth0162
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0161_eq entries0162_eq entries0163_eq entries0164_eq entries0165_eq
      fourth0163
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0162_eq entries0163_eq entries0164_eq entries0165_eq entries0166_eq
      fourth0164
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0163_eq entries0164_eq entries0165_eq entries0166_eq entries0167_eq
      fourth0165
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0164_eq entries0165_eq entries0166_eq entries0167_eq entries0168_eq
      fourth0166
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0165_eq entries0166_eq entries0167_eq entries0168_eq entries0169_eq
      fourth0167

end NavierStokes.Nonuniqueness.Exact.November.Strain
