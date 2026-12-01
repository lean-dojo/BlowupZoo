/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries069
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries070
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries071
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth062

/-!
# The rows 560 to 567 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `560` to `567` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0560` to `fourth0567` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth070_spec` (one example): `fourthTest j` passes for the rows `560` to `567`.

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

/-- The tests of the fourth differences of the row `560` pass on the stored numbers of the
rows `558`, `559`, `560`, `561`, `562`. -/
theorem fourth0560 :
    fourthInner entries0558 entries0559 entries0560 entries0561 entries0562 = true := by
  cega

/-- The tests of the fourth differences of the row `561` pass on the stored numbers of the
rows `559`, `560`, `561`, `562`, `563`. -/
theorem fourth0561 :
    fourthInner entries0559 entries0560 entries0561 entries0562 entries0563 = true := by
  cega

/-- The tests of the fourth differences of the row `562` pass on the stored numbers of the
rows `560`, `561`, `562`, `563`, `564`. -/
theorem fourth0562 :
    fourthInner entries0560 entries0561 entries0562 entries0563 entries0564 = true := by
  cega

/-- The tests of the fourth differences of the row `563` pass on the stored numbers of the
rows `561`, `562`, `563`, `564`, `565`. -/
theorem fourth0563 :
    fourthInner entries0561 entries0562 entries0563 entries0564 entries0565 = true := by
  cega

/-- The tests of the fourth differences of the row `564` pass on the stored numbers of the
rows `562`, `563`, `564`, `565`, `566`. -/
theorem fourth0564 :
    fourthInner entries0562 entries0563 entries0564 entries0565 entries0566 = true := by
  cega

/-- The tests of the fourth differences of the row `565` pass on the stored numbers of the
rows `563`, `564`, `565`, `566`, `567`. -/
theorem fourth0565 :
    fourthInner entries0563 entries0564 entries0565 entries0566 entries0567 = true := by
  cega

/-- The tests of the fourth differences of the row `566` pass on the stored numbers of the
rows `564`, `565`, `566`, `567`, `568`. -/
theorem fourth0566 :
    fourthInner entries0564 entries0565 entries0566 entries0567 entries0568 = true := by
  cega

/-- The tests of the fourth differences of the row `567` pass on the stored numbers of the
rows `565`, `566`, `567`, `568`, `569`. -/
theorem fourth0567 :
    fourthInner entries0565 entries0566 entries0567 entries0568 entries0569 = true := by
  cega

/-- The test `fourthTest j` passes for `560 ≤ j ≤ 567`. -/
theorem fourth070_spec (j : ℕ) (ha : 560 ≤ j) (hb : j ≤ 567) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0558_eq entries0559_eq entries0560_eq entries0561_eq entries0562_eq
      fourth0560
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0559_eq entries0560_eq entries0561_eq entries0562_eq entries0563_eq
      fourth0561
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0560_eq entries0561_eq entries0562_eq entries0563_eq entries0564_eq
      fourth0562
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0561_eq entries0562_eq entries0563_eq entries0564_eq entries0565_eq
      fourth0563
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0562_eq entries0563_eq entries0564_eq entries0565_eq entries0566_eq
      fourth0564
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0563_eq entries0564_eq entries0565_eq entries0566_eq entries0567_eq
      fourth0565
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0564_eq entries0565_eq entries0566_eq entries0567_eq entries0568_eq
      fourth0566
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0565_eq entries0566_eq entries0567_eq entries0568_eq entries0569_eq
      fourth0567

end NavierStokes.Nonuniqueness.Exact.November.Strain
