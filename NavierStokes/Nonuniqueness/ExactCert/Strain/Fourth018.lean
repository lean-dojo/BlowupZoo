/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries017
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries018
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries019
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth010

/-!
# The rows 144 to 151 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `144` to `151` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0144` to `fourth0151` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth018_spec` (one example): `fourthTest j` passes for the rows `144` to `151`.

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

/-- The tests of the fourth differences of the row `144` pass on the stored numbers of the
rows `142`, `143`, `144`, `145`, `146`. -/
theorem fourth0144 :
    fourthInner entries0142 entries0143 entries0144 entries0145 entries0146 = true := by
  cega

/-- The tests of the fourth differences of the row `145` pass on the stored numbers of the
rows `143`, `144`, `145`, `146`, `147`. -/
theorem fourth0145 :
    fourthInner entries0143 entries0144 entries0145 entries0146 entries0147 = true := by
  cega

/-- The tests of the fourth differences of the row `146` pass on the stored numbers of the
rows `144`, `145`, `146`, `147`, `148`. -/
theorem fourth0146 :
    fourthInner entries0144 entries0145 entries0146 entries0147 entries0148 = true := by
  cega

/-- The tests of the fourth differences of the row `147` pass on the stored numbers of the
rows `145`, `146`, `147`, `148`, `149`. -/
theorem fourth0147 :
    fourthInner entries0145 entries0146 entries0147 entries0148 entries0149 = true := by
  cega

/-- The tests of the fourth differences of the row `148` pass on the stored numbers of the
rows `146`, `147`, `148`, `149`, `150`. -/
theorem fourth0148 :
    fourthInner entries0146 entries0147 entries0148 entries0149 entries0150 = true := by
  cega

/-- The tests of the fourth differences of the row `149` pass on the stored numbers of the
rows `147`, `148`, `149`, `150`, `151`. -/
theorem fourth0149 :
    fourthInner entries0147 entries0148 entries0149 entries0150 entries0151 = true := by
  cega

/-- The tests of the fourth differences of the row `150` pass on the stored numbers of the
rows `148`, `149`, `150`, `151`, `152`. -/
theorem fourth0150 :
    fourthInner entries0148 entries0149 entries0150 entries0151 entries0152 = true := by
  cega

/-- The tests of the fourth differences of the row `151` pass on the stored numbers of the
rows `149`, `150`, `151`, `152`, `153`. -/
theorem fourth0151 :
    fourthInner entries0149 entries0150 entries0151 entries0152 entries0153 = true := by
  cega

/-- The test `fourthTest j` passes for `144 ≤ j ≤ 151`. -/
theorem fourth018_spec (j : ℕ) (ha : 144 ≤ j) (hb : j ≤ 151) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0142_eq entries0143_eq entries0144_eq entries0145_eq entries0146_eq
      fourth0144
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0143_eq entries0144_eq entries0145_eq entries0146_eq entries0147_eq
      fourth0145
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0144_eq entries0145_eq entries0146_eq entries0147_eq entries0148_eq
      fourth0146
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0145_eq entries0146_eq entries0147_eq entries0148_eq entries0149_eq
      fourth0147
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0146_eq entries0147_eq entries0148_eq entries0149_eq entries0150_eq
      fourth0148
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0147_eq entries0148_eq entries0149_eq entries0150_eq entries0151_eq
      fourth0149
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0148_eq entries0149_eq entries0150_eq entries0151_eq entries0152_eq
      fourth0150
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0149_eq entries0150_eq entries0151_eq entries0152_eq entries0153_eq
      fourth0151

end NavierStokes.Nonuniqueness.Exact.November.Strain
