/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries115
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries116
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries117
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth108

/-!
# The rows 928 to 935 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `928` to `935` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0928` to `fourth0935` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth116_spec` (one example): `fourthTest j` passes for the rows `928` to `935`.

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

/-- The tests of the fourth differences of the row `928` pass on the stored numbers of the
rows `926`, `927`, `928`, `929`, `930`. -/
theorem fourth0928 :
    fourthInner entries0926 entries0927 entries0928 entries0929 entries0930 = true := by
  cega

/-- The tests of the fourth differences of the row `929` pass on the stored numbers of the
rows `927`, `928`, `929`, `930`, `931`. -/
theorem fourth0929 :
    fourthInner entries0927 entries0928 entries0929 entries0930 entries0931 = true := by
  cega

/-- The tests of the fourth differences of the row `930` pass on the stored numbers of the
rows `928`, `929`, `930`, `931`, `932`. -/
theorem fourth0930 :
    fourthInner entries0928 entries0929 entries0930 entries0931 entries0932 = true := by
  cega

/-- The tests of the fourth differences of the row `931` pass on the stored numbers of the
rows `929`, `930`, `931`, `932`, `933`. -/
theorem fourth0931 :
    fourthInner entries0929 entries0930 entries0931 entries0932 entries0933 = true := by
  cega

/-- The tests of the fourth differences of the row `932` pass on the stored numbers of the
rows `930`, `931`, `932`, `933`, `934`. -/
theorem fourth0932 :
    fourthInner entries0930 entries0931 entries0932 entries0933 entries0934 = true := by
  cega

/-- The tests of the fourth differences of the row `933` pass on the stored numbers of the
rows `931`, `932`, `933`, `934`, `935`. -/
theorem fourth0933 :
    fourthInner entries0931 entries0932 entries0933 entries0934 entries0935 = true := by
  cega

/-- The tests of the fourth differences of the row `934` pass on the stored numbers of the
rows `932`, `933`, `934`, `935`, `936`. -/
theorem fourth0934 :
    fourthInner entries0932 entries0933 entries0934 entries0935 entries0936 = true := by
  cega

/-- The tests of the fourth differences of the row `935` pass on the stored numbers of the
rows `933`, `934`, `935`, `936`, `937`. -/
theorem fourth0935 :
    fourthInner entries0933 entries0934 entries0935 entries0936 entries0937 = true := by
  cega

/-- The test `fourthTest j` passes for `928 ≤ j ≤ 935`. -/
theorem fourth116_spec (j : ℕ) (ha : 928 ≤ j) (hb : j ≤ 935) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0926_eq entries0927_eq entries0928_eq entries0929_eq entries0930_eq
      fourth0928
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0927_eq entries0928_eq entries0929_eq entries0930_eq entries0931_eq
      fourth0929
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0928_eq entries0929_eq entries0930_eq entries0931_eq entries0932_eq
      fourth0930
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0929_eq entries0930_eq entries0931_eq entries0932_eq entries0933_eq
      fourth0931
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0930_eq entries0931_eq entries0932_eq entries0933_eq entries0934_eq
      fourth0932
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0931_eq entries0932_eq entries0933_eq entries0934_eq entries0935_eq
      fourth0933
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0932_eq entries0933_eq entries0934_eq entries0935_eq entries0936_eq
      fourth0934
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0933_eq entries0934_eq entries0935_eq entries0936_eq entries0937_eq
      fourth0935

end NavierStokes.Nonuniqueness.Exact.November.Strain
