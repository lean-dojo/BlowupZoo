/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries106
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries107
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries108
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth099

/-!
# The rows 856 to 863 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `856` to `863` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0856` to `fourth0863` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth107_spec` (one example): `fourthTest j` passes for the rows `856` to `863`.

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

/-- The tests of the fourth differences of the row `856` pass on the stored numbers of the
rows `854`, `855`, `856`, `857`, `858`. -/
theorem fourth0856 :
    fourthInner entries0854 entries0855 entries0856 entries0857 entries0858 = true := by
  cega

/-- The tests of the fourth differences of the row `857` pass on the stored numbers of the
rows `855`, `856`, `857`, `858`, `859`. -/
theorem fourth0857 :
    fourthInner entries0855 entries0856 entries0857 entries0858 entries0859 = true := by
  cega

/-- The tests of the fourth differences of the row `858` pass on the stored numbers of the
rows `856`, `857`, `858`, `859`, `860`. -/
theorem fourth0858 :
    fourthInner entries0856 entries0857 entries0858 entries0859 entries0860 = true := by
  cega

/-- The tests of the fourth differences of the row `859` pass on the stored numbers of the
rows `857`, `858`, `859`, `860`, `861`. -/
theorem fourth0859 :
    fourthInner entries0857 entries0858 entries0859 entries0860 entries0861 = true := by
  cega

/-- The tests of the fourth differences of the row `860` pass on the stored numbers of the
rows `858`, `859`, `860`, `861`, `862`. -/
theorem fourth0860 :
    fourthInner entries0858 entries0859 entries0860 entries0861 entries0862 = true := by
  cega

/-- The tests of the fourth differences of the row `861` pass on the stored numbers of the
rows `859`, `860`, `861`, `862`, `863`. -/
theorem fourth0861 :
    fourthInner entries0859 entries0860 entries0861 entries0862 entries0863 = true := by
  cega

/-- The tests of the fourth differences of the row `862` pass on the stored numbers of the
rows `860`, `861`, `862`, `863`, `864`. -/
theorem fourth0862 :
    fourthInner entries0860 entries0861 entries0862 entries0863 entries0864 = true := by
  cega

/-- The tests of the fourth differences of the row `863` pass on the stored numbers of the
rows `861`, `862`, `863`, `864`, `865`. -/
theorem fourth0863 :
    fourthInner entries0861 entries0862 entries0863 entries0864 entries0865 = true := by
  cega

/-- The test `fourthTest j` passes for `856 ≤ j ≤ 863`. -/
theorem fourth107_spec (j : ℕ) (ha : 856 ≤ j) (hb : j ≤ 863) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0854_eq entries0855_eq entries0856_eq entries0857_eq entries0858_eq
      fourth0856
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0855_eq entries0856_eq entries0857_eq entries0858_eq entries0859_eq
      fourth0857
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0856_eq entries0857_eq entries0858_eq entries0859_eq entries0860_eq
      fourth0858
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0857_eq entries0858_eq entries0859_eq entries0860_eq entries0861_eq
      fourth0859
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0858_eq entries0859_eq entries0860_eq entries0861_eq entries0862_eq
      fourth0860
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0859_eq entries0860_eq entries0861_eq entries0862_eq entries0863_eq
      fourth0861
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0860_eq entries0861_eq entries0862_eq entries0863_eq entries0864_eq
      fourth0862
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0861_eq entries0862_eq entries0863_eq entries0864_eq entries0865_eq
      fourth0863

end NavierStokes.Nonuniqueness.Exact.November.Strain
