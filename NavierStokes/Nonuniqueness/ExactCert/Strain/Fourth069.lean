/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries068
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries069
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries070
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth061

/-!
# The rows 552 to 559 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `552` to `559` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0552` to `fourth0559` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth069_spec` (one example): `fourthTest j` passes for the rows `552` to `559`.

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

/-- The tests of the fourth differences of the row `552` pass on the stored numbers of the
rows `550`, `551`, `552`, `553`, `554`. -/
theorem fourth0552 :
    fourthInner entries0550 entries0551 entries0552 entries0553 entries0554 = true := by
  cega

/-- The tests of the fourth differences of the row `553` pass on the stored numbers of the
rows `551`, `552`, `553`, `554`, `555`. -/
theorem fourth0553 :
    fourthInner entries0551 entries0552 entries0553 entries0554 entries0555 = true := by
  cega

/-- The tests of the fourth differences of the row `554` pass on the stored numbers of the
rows `552`, `553`, `554`, `555`, `556`. -/
theorem fourth0554 :
    fourthInner entries0552 entries0553 entries0554 entries0555 entries0556 = true := by
  cega

/-- The tests of the fourth differences of the row `555` pass on the stored numbers of the
rows `553`, `554`, `555`, `556`, `557`. -/
theorem fourth0555 :
    fourthInner entries0553 entries0554 entries0555 entries0556 entries0557 = true := by
  cega

/-- The tests of the fourth differences of the row `556` pass on the stored numbers of the
rows `554`, `555`, `556`, `557`, `558`. -/
theorem fourth0556 :
    fourthInner entries0554 entries0555 entries0556 entries0557 entries0558 = true := by
  cega

/-- The tests of the fourth differences of the row `557` pass on the stored numbers of the
rows `555`, `556`, `557`, `558`, `559`. -/
theorem fourth0557 :
    fourthInner entries0555 entries0556 entries0557 entries0558 entries0559 = true := by
  cega

/-- The tests of the fourth differences of the row `558` pass on the stored numbers of the
rows `556`, `557`, `558`, `559`, `560`. -/
theorem fourth0558 :
    fourthInner entries0556 entries0557 entries0558 entries0559 entries0560 = true := by
  cega

/-- The tests of the fourth differences of the row `559` pass on the stored numbers of the
rows `557`, `558`, `559`, `560`, `561`. -/
theorem fourth0559 :
    fourthInner entries0557 entries0558 entries0559 entries0560 entries0561 = true := by
  cega

/-- The test `fourthTest j` passes for `552 ≤ j ≤ 559`. -/
theorem fourth069_spec (j : ℕ) (ha : 552 ≤ j) (hb : j ≤ 559) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0550_eq entries0551_eq entries0552_eq entries0553_eq entries0554_eq
      fourth0552
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0551_eq entries0552_eq entries0553_eq entries0554_eq entries0555_eq
      fourth0553
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0552_eq entries0553_eq entries0554_eq entries0555_eq entries0556_eq
      fourth0554
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0553_eq entries0554_eq entries0555_eq entries0556_eq entries0557_eq
      fourth0555
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0554_eq entries0555_eq entries0556_eq entries0557_eq entries0558_eq
      fourth0556
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0555_eq entries0556_eq entries0557_eq entries0558_eq entries0559_eq
      fourth0557
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0556_eq entries0557_eq entries0558_eq entries0559_eq entries0560_eq
      fourth0558
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0557_eq entries0558_eq entries0559_eq entries0560_eq entries0561_eq
      fourth0559

end NavierStokes.Nonuniqueness.Exact.November.Strain
