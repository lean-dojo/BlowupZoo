/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries094
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries095
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries096
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth087

/-!
# The rows 760 to 767 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `760` to `767` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0760` to `fourth0767` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth095_spec` (one example): `fourthTest j` passes for the rows `760` to `767`.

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

/-- The tests of the fourth differences of the row `760` pass on the stored numbers of the
rows `758`, `759`, `760`, `761`, `762`. -/
theorem fourth0760 :
    fourthInner entries0758 entries0759 entries0760 entries0761 entries0762 = true := by
  cega

/-- The tests of the fourth differences of the row `761` pass on the stored numbers of the
rows `759`, `760`, `761`, `762`, `763`. -/
theorem fourth0761 :
    fourthInner entries0759 entries0760 entries0761 entries0762 entries0763 = true := by
  cega

/-- The tests of the fourth differences of the row `762` pass on the stored numbers of the
rows `760`, `761`, `762`, `763`, `764`. -/
theorem fourth0762 :
    fourthInner entries0760 entries0761 entries0762 entries0763 entries0764 = true := by
  cega

/-- The tests of the fourth differences of the row `763` pass on the stored numbers of the
rows `761`, `762`, `763`, `764`, `765`. -/
theorem fourth0763 :
    fourthInner entries0761 entries0762 entries0763 entries0764 entries0765 = true := by
  cega

/-- The tests of the fourth differences of the row `764` pass on the stored numbers of the
rows `762`, `763`, `764`, `765`, `766`. -/
theorem fourth0764 :
    fourthInner entries0762 entries0763 entries0764 entries0765 entries0766 = true := by
  cega

/-- The tests of the fourth differences of the row `765` pass on the stored numbers of the
rows `763`, `764`, `765`, `766`, `767`. -/
theorem fourth0765 :
    fourthInner entries0763 entries0764 entries0765 entries0766 entries0767 = true := by
  cega

/-- The tests of the fourth differences of the row `766` pass on the stored numbers of the
rows `764`, `765`, `766`, `767`, `768`. -/
theorem fourth0766 :
    fourthInner entries0764 entries0765 entries0766 entries0767 entries0768 = true := by
  cega

/-- The tests of the fourth differences of the row `767` pass on the stored numbers of the
rows `765`, `766`, `767`, `768`, `769`. -/
theorem fourth0767 :
    fourthInner entries0765 entries0766 entries0767 entries0768 entries0769 = true := by
  cega

/-- The test `fourthTest j` passes for `760 ≤ j ≤ 767`. -/
theorem fourth095_spec (j : ℕ) (ha : 760 ≤ j) (hb : j ≤ 767) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0758_eq entries0759_eq entries0760_eq entries0761_eq entries0762_eq
      fourth0760
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0759_eq entries0760_eq entries0761_eq entries0762_eq entries0763_eq
      fourth0761
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0760_eq entries0761_eq entries0762_eq entries0763_eq entries0764_eq
      fourth0762
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0761_eq entries0762_eq entries0763_eq entries0764_eq entries0765_eq
      fourth0763
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0762_eq entries0763_eq entries0764_eq entries0765_eq entries0766_eq
      fourth0764
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0763_eq entries0764_eq entries0765_eq entries0766_eq entries0767_eq
      fourth0765
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0764_eq entries0765_eq entries0766_eq entries0767_eq entries0768_eq
      fourth0766
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0765_eq entries0766_eq entries0767_eq entries0768_eq entries0769_eq
      fourth0767

end NavierStokes.Nonuniqueness.Exact.November.Strain
