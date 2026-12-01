/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries116
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries117
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries118
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth109

/-!
# The rows 936 to 943 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `936` to `943` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0936` to `fourth0943` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth117_spec` (one example): `fourthTest j` passes for the rows `936` to `943`.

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

/-- The tests of the fourth differences of the row `936` pass on the stored numbers of the
rows `934`, `935`, `936`, `937`, `938`. -/
theorem fourth0936 :
    fourthInner entries0934 entries0935 entries0936 entries0937 entries0938 = true := by
  cega

/-- The tests of the fourth differences of the row `937` pass on the stored numbers of the
rows `935`, `936`, `937`, `938`, `939`. -/
theorem fourth0937 :
    fourthInner entries0935 entries0936 entries0937 entries0938 entries0939 = true := by
  cega

/-- The tests of the fourth differences of the row `938` pass on the stored numbers of the
rows `936`, `937`, `938`, `939`, `940`. -/
theorem fourth0938 :
    fourthInner entries0936 entries0937 entries0938 entries0939 entries0940 = true := by
  cega

/-- The tests of the fourth differences of the row `939` pass on the stored numbers of the
rows `937`, `938`, `939`, `940`, `941`. -/
theorem fourth0939 :
    fourthInner entries0937 entries0938 entries0939 entries0940 entries0941 = true := by
  cega

/-- The tests of the fourth differences of the row `940` pass on the stored numbers of the
rows `938`, `939`, `940`, `941`, `942`. -/
theorem fourth0940 :
    fourthInner entries0938 entries0939 entries0940 entries0941 entries0942 = true := by
  cega

/-- The tests of the fourth differences of the row `941` pass on the stored numbers of the
rows `939`, `940`, `941`, `942`, `943`. -/
theorem fourth0941 :
    fourthInner entries0939 entries0940 entries0941 entries0942 entries0943 = true := by
  cega

/-- The tests of the fourth differences of the row `942` pass on the stored numbers of the
rows `940`, `941`, `942`, `943`, `944`. -/
theorem fourth0942 :
    fourthInner entries0940 entries0941 entries0942 entries0943 entries0944 = true := by
  cega

/-- The tests of the fourth differences of the row `943` pass on the stored numbers of the
rows `941`, `942`, `943`, `944`, `945`. -/
theorem fourth0943 :
    fourthInner entries0941 entries0942 entries0943 entries0944 entries0945 = true := by
  cega

/-- The test `fourthTest j` passes for `936 ≤ j ≤ 943`. -/
theorem fourth117_spec (j : ℕ) (ha : 936 ≤ j) (hb : j ≤ 943) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0934_eq entries0935_eq entries0936_eq entries0937_eq entries0938_eq
      fourth0936
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0935_eq entries0936_eq entries0937_eq entries0938_eq entries0939_eq
      fourth0937
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0936_eq entries0937_eq entries0938_eq entries0939_eq entries0940_eq
      fourth0938
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0937_eq entries0938_eq entries0939_eq entries0940_eq entries0941_eq
      fourth0939
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0938_eq entries0939_eq entries0940_eq entries0941_eq entries0942_eq
      fourth0940
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0939_eq entries0940_eq entries0941_eq entries0942_eq entries0943_eq
      fourth0941
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0940_eq entries0941_eq entries0942_eq entries0943_eq entries0944_eq
      fourth0942
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0941_eq entries0942_eq entries0943_eq entries0944_eq entries0945_eq
      fourth0943

end NavierStokes.Nonuniqueness.Exact.November.Strain
