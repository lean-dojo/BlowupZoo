/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries084
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries085
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries086
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth077

/-!
# The rows 680 to 687 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `680` to `687` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0680` to `fourth0687` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth085_spec` (one example): `fourthTest j` passes for the rows `680` to `687`.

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

/-- The tests of the fourth differences of the row `680` pass on the stored numbers of the
rows `678`, `679`, `680`, `681`, `682`. -/
theorem fourth0680 :
    fourthInner entries0678 entries0679 entries0680 entries0681 entries0682 = true := by
  cega

/-- The tests of the fourth differences of the row `681` pass on the stored numbers of the
rows `679`, `680`, `681`, `682`, `683`. -/
theorem fourth0681 :
    fourthInner entries0679 entries0680 entries0681 entries0682 entries0683 = true := by
  cega

/-- The tests of the fourth differences of the row `682` pass on the stored numbers of the
rows `680`, `681`, `682`, `683`, `684`. -/
theorem fourth0682 :
    fourthInner entries0680 entries0681 entries0682 entries0683 entries0684 = true := by
  cega

/-- The tests of the fourth differences of the row `683` pass on the stored numbers of the
rows `681`, `682`, `683`, `684`, `685`. -/
theorem fourth0683 :
    fourthInner entries0681 entries0682 entries0683 entries0684 entries0685 = true := by
  cega

/-- The tests of the fourth differences of the row `684` pass on the stored numbers of the
rows `682`, `683`, `684`, `685`, `686`. -/
theorem fourth0684 :
    fourthInner entries0682 entries0683 entries0684 entries0685 entries0686 = true := by
  cega

/-- The tests of the fourth differences of the row `685` pass on the stored numbers of the
rows `683`, `684`, `685`, `686`, `687`. -/
theorem fourth0685 :
    fourthInner entries0683 entries0684 entries0685 entries0686 entries0687 = true := by
  cega

/-- The tests of the fourth differences of the row `686` pass on the stored numbers of the
rows `684`, `685`, `686`, `687`, `688`. -/
theorem fourth0686 :
    fourthInner entries0684 entries0685 entries0686 entries0687 entries0688 = true := by
  cega

/-- The tests of the fourth differences of the row `687` pass on the stored numbers of the
rows `685`, `686`, `687`, `688`, `689`. -/
theorem fourth0687 :
    fourthInner entries0685 entries0686 entries0687 entries0688 entries0689 = true := by
  cega

/-- The test `fourthTest j` passes for `680 ≤ j ≤ 687`. -/
theorem fourth085_spec (j : ℕ) (ha : 680 ≤ j) (hb : j ≤ 687) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0678_eq entries0679_eq entries0680_eq entries0681_eq entries0682_eq
      fourth0680
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0679_eq entries0680_eq entries0681_eq entries0682_eq entries0683_eq
      fourth0681
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0680_eq entries0681_eq entries0682_eq entries0683_eq entries0684_eq
      fourth0682
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0681_eq entries0682_eq entries0683_eq entries0684_eq entries0685_eq
      fourth0683
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0682_eq entries0683_eq entries0684_eq entries0685_eq entries0686_eq
      fourth0684
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0683_eq entries0684_eq entries0685_eq entries0686_eq entries0687_eq
      fourth0685
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0684_eq entries0685_eq entries0686_eq entries0687_eq entries0688_eq
      fourth0686
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0685_eq entries0686_eq entries0687_eq entries0688_eq entries0689_eq
      fourth0687

end NavierStokes.Nonuniqueness.Exact.November.Strain
