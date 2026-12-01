/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries009
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries010
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries011
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth002

/-!
# The rows 80 to 87 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `80` to `87` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0080` to `fourth0087` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth010_spec` (one example): `fourthTest j` passes for the rows `80` to `87`.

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

/-- The tests of the fourth differences of the row `80` pass on the stored numbers of the
rows `78`, `79`, `80`, `81`, `82`. -/
theorem fourth0080 :
    fourthInner entries0078 entries0079 entries0080 entries0081 entries0082 = true := by
  cega

/-- The tests of the fourth differences of the row `81` pass on the stored numbers of the
rows `79`, `80`, `81`, `82`, `83`. -/
theorem fourth0081 :
    fourthInner entries0079 entries0080 entries0081 entries0082 entries0083 = true := by
  cega

/-- The tests of the fourth differences of the row `82` pass on the stored numbers of the
rows `80`, `81`, `82`, `83`, `84`. -/
theorem fourth0082 :
    fourthInner entries0080 entries0081 entries0082 entries0083 entries0084 = true := by
  cega

/-- The tests of the fourth differences of the row `83` pass on the stored numbers of the
rows `81`, `82`, `83`, `84`, `85`. -/
theorem fourth0083 :
    fourthInner entries0081 entries0082 entries0083 entries0084 entries0085 = true := by
  cega

/-- The tests of the fourth differences of the row `84` pass on the stored numbers of the
rows `82`, `83`, `84`, `85`, `86`. -/
theorem fourth0084 :
    fourthInner entries0082 entries0083 entries0084 entries0085 entries0086 = true := by
  cega

/-- The tests of the fourth differences of the row `85` pass on the stored numbers of the
rows `83`, `84`, `85`, `86`, `87`. -/
theorem fourth0085 :
    fourthInner entries0083 entries0084 entries0085 entries0086 entries0087 = true := by
  cega

/-- The tests of the fourth differences of the row `86` pass on the stored numbers of the
rows `84`, `85`, `86`, `87`, `88`. -/
theorem fourth0086 :
    fourthInner entries0084 entries0085 entries0086 entries0087 entries0088 = true := by
  cega

/-- The tests of the fourth differences of the row `87` pass on the stored numbers of the
rows `85`, `86`, `87`, `88`, `89`. -/
theorem fourth0087 :
    fourthInner entries0085 entries0086 entries0087 entries0088 entries0089 = true := by
  cega

/-- The test `fourthTest j` passes for `80 ≤ j ≤ 87`. -/
theorem fourth010_spec (j : ℕ) (ha : 80 ≤ j) (hb : j ≤ 87) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0078_eq entries0079_eq entries0080_eq entries0081_eq entries0082_eq
      fourth0080
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0079_eq entries0080_eq entries0081_eq entries0082_eq entries0083_eq
      fourth0081
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0080_eq entries0081_eq entries0082_eq entries0083_eq entries0084_eq
      fourth0082
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0081_eq entries0082_eq entries0083_eq entries0084_eq entries0085_eq
      fourth0083
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0082_eq entries0083_eq entries0084_eq entries0085_eq entries0086_eq
      fourth0084
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0083_eq entries0084_eq entries0085_eq entries0086_eq entries0087_eq
      fourth0085
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0084_eq entries0085_eq entries0086_eq entries0087_eq entries0088_eq
      fourth0086
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0085_eq entries0086_eq entries0087_eq entries0088_eq entries0089_eq
      fourth0087

end NavierStokes.Nonuniqueness.Exact.November.Strain
