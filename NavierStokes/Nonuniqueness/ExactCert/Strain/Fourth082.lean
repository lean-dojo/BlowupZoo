/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries081
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries082
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries083
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth074

/-!
# The rows 656 to 663 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `656` to `663` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0656` to `fourth0663` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth082_spec` (one example): `fourthTest j` passes for the rows `656` to `663`.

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

/-- The tests of the fourth differences of the row `656` pass on the stored numbers of the
rows `654`, `655`, `656`, `657`, `658`. -/
theorem fourth0656 :
    fourthInner entries0654 entries0655 entries0656 entries0657 entries0658 = true := by
  cega

/-- The tests of the fourth differences of the row `657` pass on the stored numbers of the
rows `655`, `656`, `657`, `658`, `659`. -/
theorem fourth0657 :
    fourthInner entries0655 entries0656 entries0657 entries0658 entries0659 = true := by
  cega

/-- The tests of the fourth differences of the row `658` pass on the stored numbers of the
rows `656`, `657`, `658`, `659`, `660`. -/
theorem fourth0658 :
    fourthInner entries0656 entries0657 entries0658 entries0659 entries0660 = true := by
  cega

/-- The tests of the fourth differences of the row `659` pass on the stored numbers of the
rows `657`, `658`, `659`, `660`, `661`. -/
theorem fourth0659 :
    fourthInner entries0657 entries0658 entries0659 entries0660 entries0661 = true := by
  cega

/-- The tests of the fourth differences of the row `660` pass on the stored numbers of the
rows `658`, `659`, `660`, `661`, `662`. -/
theorem fourth0660 :
    fourthInner entries0658 entries0659 entries0660 entries0661 entries0662 = true := by
  cega

/-- The tests of the fourth differences of the row `661` pass on the stored numbers of the
rows `659`, `660`, `661`, `662`, `663`. -/
theorem fourth0661 :
    fourthInner entries0659 entries0660 entries0661 entries0662 entries0663 = true := by
  cega

/-- The tests of the fourth differences of the row `662` pass on the stored numbers of the
rows `660`, `661`, `662`, `663`, `664`. -/
theorem fourth0662 :
    fourthInner entries0660 entries0661 entries0662 entries0663 entries0664 = true := by
  cega

/-- The tests of the fourth differences of the row `663` pass on the stored numbers of the
rows `661`, `662`, `663`, `664`, `665`. -/
theorem fourth0663 :
    fourthInner entries0661 entries0662 entries0663 entries0664 entries0665 = true := by
  cega

/-- The test `fourthTest j` passes for `656 ≤ j ≤ 663`. -/
theorem fourth082_spec (j : ℕ) (ha : 656 ≤ j) (hb : j ≤ 663) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0654_eq entries0655_eq entries0656_eq entries0657_eq entries0658_eq
      fourth0656
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0655_eq entries0656_eq entries0657_eq entries0658_eq entries0659_eq
      fourth0657
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0656_eq entries0657_eq entries0658_eq entries0659_eq entries0660_eq
      fourth0658
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0657_eq entries0658_eq entries0659_eq entries0660_eq entries0661_eq
      fourth0659
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0658_eq entries0659_eq entries0660_eq entries0661_eq entries0662_eq
      fourth0660
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0659_eq entries0660_eq entries0661_eq entries0662_eq entries0663_eq
      fourth0661
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0660_eq entries0661_eq entries0662_eq entries0663_eq entries0664_eq
      fourth0662
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0661_eq entries0662_eq entries0663_eq entries0664_eq entries0665_eq
      fourth0663

end NavierStokes.Nonuniqueness.Exact.November.Strain
