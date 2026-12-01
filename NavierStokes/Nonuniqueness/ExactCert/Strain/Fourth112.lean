/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries111
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries112
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries113
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth104

/-!
# The rows 896 to 903 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `896` to `903` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0896` to `fourth0903` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth112_spec` (one example): `fourthTest j` passes for the rows `896` to `903`.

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

/-- The tests of the fourth differences of the row `896` pass on the stored numbers of the
rows `894`, `895`, `896`, `897`, `898`. -/
theorem fourth0896 :
    fourthInner entries0894 entries0895 entries0896 entries0897 entries0898 = true := by
  cega

/-- The tests of the fourth differences of the row `897` pass on the stored numbers of the
rows `895`, `896`, `897`, `898`, `899`. -/
theorem fourth0897 :
    fourthInner entries0895 entries0896 entries0897 entries0898 entries0899 = true := by
  cega

/-- The tests of the fourth differences of the row `898` pass on the stored numbers of the
rows `896`, `897`, `898`, `899`, `900`. -/
theorem fourth0898 :
    fourthInner entries0896 entries0897 entries0898 entries0899 entries0900 = true := by
  cega

/-- The tests of the fourth differences of the row `899` pass on the stored numbers of the
rows `897`, `898`, `899`, `900`, `901`. -/
theorem fourth0899 :
    fourthInner entries0897 entries0898 entries0899 entries0900 entries0901 = true := by
  cega

/-- The tests of the fourth differences of the row `900` pass on the stored numbers of the
rows `898`, `899`, `900`, `901`, `902`. -/
theorem fourth0900 :
    fourthInner entries0898 entries0899 entries0900 entries0901 entries0902 = true := by
  cega

/-- The tests of the fourth differences of the row `901` pass on the stored numbers of the
rows `899`, `900`, `901`, `902`, `903`. -/
theorem fourth0901 :
    fourthInner entries0899 entries0900 entries0901 entries0902 entries0903 = true := by
  cega

/-- The tests of the fourth differences of the row `902` pass on the stored numbers of the
rows `900`, `901`, `902`, `903`, `904`. -/
theorem fourth0902 :
    fourthInner entries0900 entries0901 entries0902 entries0903 entries0904 = true := by
  cega

/-- The tests of the fourth differences of the row `903` pass on the stored numbers of the
rows `901`, `902`, `903`, `904`, `905`. -/
theorem fourth0903 :
    fourthInner entries0901 entries0902 entries0903 entries0904 entries0905 = true := by
  cega

/-- The test `fourthTest j` passes for `896 ≤ j ≤ 903`. -/
theorem fourth112_spec (j : ℕ) (ha : 896 ≤ j) (hb : j ≤ 903) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0894_eq entries0895_eq entries0896_eq entries0897_eq entries0898_eq
      fourth0896
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0895_eq entries0896_eq entries0897_eq entries0898_eq entries0899_eq
      fourth0897
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0896_eq entries0897_eq entries0898_eq entries0899_eq entries0900_eq
      fourth0898
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0897_eq entries0898_eq entries0899_eq entries0900_eq entries0901_eq
      fourth0899
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0898_eq entries0899_eq entries0900_eq entries0901_eq entries0902_eq
      fourth0900
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0899_eq entries0900_eq entries0901_eq entries0902_eq entries0903_eq
      fourth0901
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0900_eq entries0901_eq entries0902_eq entries0903_eq entries0904_eq
      fourth0902
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0901_eq entries0902_eq entries0903_eq entries0904_eq entries0905_eq
      fourth0903

end NavierStokes.Nonuniqueness.Exact.November.Strain
