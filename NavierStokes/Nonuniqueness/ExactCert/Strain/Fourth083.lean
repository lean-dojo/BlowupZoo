/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries082
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries083
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries084
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth075

/-!
# The rows 664 to 671 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `664` to `671` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0664` to `fourth0671` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth083_spec` (one example): `fourthTest j` passes for the rows `664` to `671`.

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

/-- The tests of the fourth differences of the row `664` pass on the stored numbers of the
rows `662`, `663`, `664`, `665`, `666`. -/
theorem fourth0664 :
    fourthInner entries0662 entries0663 entries0664 entries0665 entries0666 = true := by
  cega

/-- The tests of the fourth differences of the row `665` pass on the stored numbers of the
rows `663`, `664`, `665`, `666`, `667`. -/
theorem fourth0665 :
    fourthInner entries0663 entries0664 entries0665 entries0666 entries0667 = true := by
  cega

/-- The tests of the fourth differences of the row `666` pass on the stored numbers of the
rows `664`, `665`, `666`, `667`, `668`. -/
theorem fourth0666 :
    fourthInner entries0664 entries0665 entries0666 entries0667 entries0668 = true := by
  cega

/-- The tests of the fourth differences of the row `667` pass on the stored numbers of the
rows `665`, `666`, `667`, `668`, `669`. -/
theorem fourth0667 :
    fourthInner entries0665 entries0666 entries0667 entries0668 entries0669 = true := by
  cega

/-- The tests of the fourth differences of the row `668` pass on the stored numbers of the
rows `666`, `667`, `668`, `669`, `670`. -/
theorem fourth0668 :
    fourthInner entries0666 entries0667 entries0668 entries0669 entries0670 = true := by
  cega

/-- The tests of the fourth differences of the row `669` pass on the stored numbers of the
rows `667`, `668`, `669`, `670`, `671`. -/
theorem fourth0669 :
    fourthInner entries0667 entries0668 entries0669 entries0670 entries0671 = true := by
  cega

/-- The tests of the fourth differences of the row `670` pass on the stored numbers of the
rows `668`, `669`, `670`, `671`, `672`. -/
theorem fourth0670 :
    fourthInner entries0668 entries0669 entries0670 entries0671 entries0672 = true := by
  cega

/-- The tests of the fourth differences of the row `671` pass on the stored numbers of the
rows `669`, `670`, `671`, `672`, `673`. -/
theorem fourth0671 :
    fourthInner entries0669 entries0670 entries0671 entries0672 entries0673 = true := by
  cega

/-- The test `fourthTest j` passes for `664 ≤ j ≤ 671`. -/
theorem fourth083_spec (j : ℕ) (ha : 664 ≤ j) (hb : j ≤ 671) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0662_eq entries0663_eq entries0664_eq entries0665_eq entries0666_eq
      fourth0664
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0663_eq entries0664_eq entries0665_eq entries0666_eq entries0667_eq
      fourth0665
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0664_eq entries0665_eq entries0666_eq entries0667_eq entries0668_eq
      fourth0666
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0665_eq entries0666_eq entries0667_eq entries0668_eq entries0669_eq
      fourth0667
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0666_eq entries0667_eq entries0668_eq entries0669_eq entries0670_eq
      fourth0668
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0667_eq entries0668_eq entries0669_eq entries0670_eq entries0671_eq
      fourth0669
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0668_eq entries0669_eq entries0670_eq entries0671_eq entries0672_eq
      fourth0670
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0669_eq entries0670_eq entries0671_eq entries0672_eq entries0673_eq
      fourth0671

end NavierStokes.Nonuniqueness.Exact.November.Strain
