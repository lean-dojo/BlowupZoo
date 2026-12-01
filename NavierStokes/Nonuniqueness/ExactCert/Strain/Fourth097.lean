/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries096
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries097
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries098
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth089

/-!
# The rows 776 to 783 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `776` to `783` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0776` to `fourth0783` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth097_spec` (one example): `fourthTest j` passes for the rows `776` to `783`.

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

/-- The tests of the fourth differences of the row `776` pass on the stored numbers of the
rows `774`, `775`, `776`, `777`, `778`. -/
theorem fourth0776 :
    fourthInner entries0774 entries0775 entries0776 entries0777 entries0778 = true := by
  cega

/-- The tests of the fourth differences of the row `777` pass on the stored numbers of the
rows `775`, `776`, `777`, `778`, `779`. -/
theorem fourth0777 :
    fourthInner entries0775 entries0776 entries0777 entries0778 entries0779 = true := by
  cega

/-- The tests of the fourth differences of the row `778` pass on the stored numbers of the
rows `776`, `777`, `778`, `779`, `780`. -/
theorem fourth0778 :
    fourthInner entries0776 entries0777 entries0778 entries0779 entries0780 = true := by
  cega

/-- The tests of the fourth differences of the row `779` pass on the stored numbers of the
rows `777`, `778`, `779`, `780`, `781`. -/
theorem fourth0779 :
    fourthInner entries0777 entries0778 entries0779 entries0780 entries0781 = true := by
  cega

/-- The tests of the fourth differences of the row `780` pass on the stored numbers of the
rows `778`, `779`, `780`, `781`, `782`. -/
theorem fourth0780 :
    fourthInner entries0778 entries0779 entries0780 entries0781 entries0782 = true := by
  cega

/-- The tests of the fourth differences of the row `781` pass on the stored numbers of the
rows `779`, `780`, `781`, `782`, `783`. -/
theorem fourth0781 :
    fourthInner entries0779 entries0780 entries0781 entries0782 entries0783 = true := by
  cega

/-- The tests of the fourth differences of the row `782` pass on the stored numbers of the
rows `780`, `781`, `782`, `783`, `784`. -/
theorem fourth0782 :
    fourthInner entries0780 entries0781 entries0782 entries0783 entries0784 = true := by
  cega

/-- The tests of the fourth differences of the row `783` pass on the stored numbers of the
rows `781`, `782`, `783`, `784`, `785`. -/
theorem fourth0783 :
    fourthInner entries0781 entries0782 entries0783 entries0784 entries0785 = true := by
  cega

/-- The test `fourthTest j` passes for `776 ≤ j ≤ 783`. -/
theorem fourth097_spec (j : ℕ) (ha : 776 ≤ j) (hb : j ≤ 783) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0774_eq entries0775_eq entries0776_eq entries0777_eq entries0778_eq
      fourth0776
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0775_eq entries0776_eq entries0777_eq entries0778_eq entries0779_eq
      fourth0777
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0776_eq entries0777_eq entries0778_eq entries0779_eq entries0780_eq
      fourth0778
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0777_eq entries0778_eq entries0779_eq entries0780_eq entries0781_eq
      fourth0779
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0778_eq entries0779_eq entries0780_eq entries0781_eq entries0782_eq
      fourth0780
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0779_eq entries0780_eq entries0781_eq entries0782_eq entries0783_eq
      fourth0781
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0780_eq entries0781_eq entries0782_eq entries0783_eq entries0784_eq
      fourth0782
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0781_eq entries0782_eq entries0783_eq entries0784_eq entries0785_eq
      fourth0783

end NavierStokes.Nonuniqueness.Exact.November.Strain
