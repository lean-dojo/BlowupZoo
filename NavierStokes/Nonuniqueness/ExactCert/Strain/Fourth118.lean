/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries117
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries118
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries119
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth110

/-!
# The rows 944 to 951 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `944` to `951` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0944` to `fourth0951` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth118_spec` (one example): `fourthTest j` passes for the rows `944` to `951`.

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

/-- The tests of the fourth differences of the row `944` pass on the stored numbers of the
rows `942`, `943`, `944`, `945`, `946`. -/
theorem fourth0944 :
    fourthInner entries0942 entries0943 entries0944 entries0945 entries0946 = true := by
  cega

/-- The tests of the fourth differences of the row `945` pass on the stored numbers of the
rows `943`, `944`, `945`, `946`, `947`. -/
theorem fourth0945 :
    fourthInner entries0943 entries0944 entries0945 entries0946 entries0947 = true := by
  cega

/-- The tests of the fourth differences of the row `946` pass on the stored numbers of the
rows `944`, `945`, `946`, `947`, `948`. -/
theorem fourth0946 :
    fourthInner entries0944 entries0945 entries0946 entries0947 entries0948 = true := by
  cega

/-- The tests of the fourth differences of the row `947` pass on the stored numbers of the
rows `945`, `946`, `947`, `948`, `949`. -/
theorem fourth0947 :
    fourthInner entries0945 entries0946 entries0947 entries0948 entries0949 = true := by
  cega

/-- The tests of the fourth differences of the row `948` pass on the stored numbers of the
rows `946`, `947`, `948`, `949`, `950`. -/
theorem fourth0948 :
    fourthInner entries0946 entries0947 entries0948 entries0949 entries0950 = true := by
  cega

/-- The tests of the fourth differences of the row `949` pass on the stored numbers of the
rows `947`, `948`, `949`, `950`, `951`. -/
theorem fourth0949 :
    fourthInner entries0947 entries0948 entries0949 entries0950 entries0951 = true := by
  cega

/-- The tests of the fourth differences of the row `950` pass on the stored numbers of the
rows `948`, `949`, `950`, `951`, `952`. -/
theorem fourth0950 :
    fourthInner entries0948 entries0949 entries0950 entries0951 entries0952 = true := by
  cega

/-- The tests of the fourth differences of the row `951` pass on the stored numbers of the
rows `949`, `950`, `951`, `952`, `953`. -/
theorem fourth0951 :
    fourthInner entries0949 entries0950 entries0951 entries0952 entries0953 = true := by
  cega

/-- The test `fourthTest j` passes for `944 ≤ j ≤ 951`. -/
theorem fourth118_spec (j : ℕ) (ha : 944 ≤ j) (hb : j ≤ 951) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0942_eq entries0943_eq entries0944_eq entries0945_eq entries0946_eq
      fourth0944
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0943_eq entries0944_eq entries0945_eq entries0946_eq entries0947_eq
      fourth0945
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0944_eq entries0945_eq entries0946_eq entries0947_eq entries0948_eq
      fourth0946
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0945_eq entries0946_eq entries0947_eq entries0948_eq entries0949_eq
      fourth0947
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0946_eq entries0947_eq entries0948_eq entries0949_eq entries0950_eq
      fourth0948
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0947_eq entries0948_eq entries0949_eq entries0950_eq entries0951_eq
      fourth0949
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0948_eq entries0949_eq entries0950_eq entries0951_eq entries0952_eq
      fourth0950
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0949_eq entries0950_eq entries0951_eq entries0952_eq entries0953_eq
      fourth0951

end NavierStokes.Nonuniqueness.Exact.November.Strain
