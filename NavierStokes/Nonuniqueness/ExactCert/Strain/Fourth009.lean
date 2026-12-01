/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries008
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries009
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries010
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth001

/-!
# The rows 72 to 79 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `72` to `79` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0072` to `fourth0079` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth009_spec` (one example): `fourthTest j` passes for the rows `72` to `79`.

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

/-- The tests of the fourth differences of the row `72` pass on the stored numbers of the
rows `70`, `71`, `72`, `73`, `74`. -/
theorem fourth0072 :
    fourthInner entries0070 entries0071 entries0072 entries0073 entries0074 = true := by
  cega

/-- The tests of the fourth differences of the row `73` pass on the stored numbers of the
rows `71`, `72`, `73`, `74`, `75`. -/
theorem fourth0073 :
    fourthInner entries0071 entries0072 entries0073 entries0074 entries0075 = true := by
  cega

/-- The tests of the fourth differences of the row `74` pass on the stored numbers of the
rows `72`, `73`, `74`, `75`, `76`. -/
theorem fourth0074 :
    fourthInner entries0072 entries0073 entries0074 entries0075 entries0076 = true := by
  cega

/-- The tests of the fourth differences of the row `75` pass on the stored numbers of the
rows `73`, `74`, `75`, `76`, `77`. -/
theorem fourth0075 :
    fourthInner entries0073 entries0074 entries0075 entries0076 entries0077 = true := by
  cega

/-- The tests of the fourth differences of the row `76` pass on the stored numbers of the
rows `74`, `75`, `76`, `77`, `78`. -/
theorem fourth0076 :
    fourthInner entries0074 entries0075 entries0076 entries0077 entries0078 = true := by
  cega

/-- The tests of the fourth differences of the row `77` pass on the stored numbers of the
rows `75`, `76`, `77`, `78`, `79`. -/
theorem fourth0077 :
    fourthInner entries0075 entries0076 entries0077 entries0078 entries0079 = true := by
  cega

/-- The tests of the fourth differences of the row `78` pass on the stored numbers of the
rows `76`, `77`, `78`, `79`, `80`. -/
theorem fourth0078 :
    fourthInner entries0076 entries0077 entries0078 entries0079 entries0080 = true := by
  cega

/-- The tests of the fourth differences of the row `79` pass on the stored numbers of the
rows `77`, `78`, `79`, `80`, `81`. -/
theorem fourth0079 :
    fourthInner entries0077 entries0078 entries0079 entries0080 entries0081 = true := by
  cega

/-- The test `fourthTest j` passes for `72 ≤ j ≤ 79`. -/
theorem fourth009_spec (j : ℕ) (ha : 72 ≤ j) (hb : j ≤ 79) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0070_eq entries0071_eq entries0072_eq entries0073_eq entries0074_eq
      fourth0072
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0071_eq entries0072_eq entries0073_eq entries0074_eq entries0075_eq
      fourth0073
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0072_eq entries0073_eq entries0074_eq entries0075_eq entries0076_eq
      fourth0074
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0073_eq entries0074_eq entries0075_eq entries0076_eq entries0077_eq
      fourth0075
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0074_eq entries0075_eq entries0076_eq entries0077_eq entries0078_eq
      fourth0076
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0075_eq entries0076_eq entries0077_eq entries0078_eq entries0079_eq
      fourth0077
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0076_eq entries0077_eq entries0078_eq entries0079_eq entries0080_eq
      fourth0078
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0077_eq entries0078_eq entries0079_eq entries0080_eq entries0081_eq
      fourth0079

end NavierStokes.Nonuniqueness.Exact.November.Strain
