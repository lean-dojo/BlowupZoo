/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries107
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries108
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries109
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth100

/-!
# The rows 864 to 871 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `864` to `871` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0864` to `fourth0871` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth108_spec` (one example): `fourthTest j` passes for the rows `864` to `871`.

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

/-- The tests of the fourth differences of the row `864` pass on the stored numbers of the
rows `862`, `863`, `864`, `865`, `866`. -/
theorem fourth0864 :
    fourthInner entries0862 entries0863 entries0864 entries0865 entries0866 = true := by
  cega

/-- The tests of the fourth differences of the row `865` pass on the stored numbers of the
rows `863`, `864`, `865`, `866`, `867`. -/
theorem fourth0865 :
    fourthInner entries0863 entries0864 entries0865 entries0866 entries0867 = true := by
  cega

/-- The tests of the fourth differences of the row `866` pass on the stored numbers of the
rows `864`, `865`, `866`, `867`, `868`. -/
theorem fourth0866 :
    fourthInner entries0864 entries0865 entries0866 entries0867 entries0868 = true := by
  cega

/-- The tests of the fourth differences of the row `867` pass on the stored numbers of the
rows `865`, `866`, `867`, `868`, `869`. -/
theorem fourth0867 :
    fourthInner entries0865 entries0866 entries0867 entries0868 entries0869 = true := by
  cega

/-- The tests of the fourth differences of the row `868` pass on the stored numbers of the
rows `866`, `867`, `868`, `869`, `870`. -/
theorem fourth0868 :
    fourthInner entries0866 entries0867 entries0868 entries0869 entries0870 = true := by
  cega

/-- The tests of the fourth differences of the row `869` pass on the stored numbers of the
rows `867`, `868`, `869`, `870`, `871`. -/
theorem fourth0869 :
    fourthInner entries0867 entries0868 entries0869 entries0870 entries0871 = true := by
  cega

/-- The tests of the fourth differences of the row `870` pass on the stored numbers of the
rows `868`, `869`, `870`, `871`, `872`. -/
theorem fourth0870 :
    fourthInner entries0868 entries0869 entries0870 entries0871 entries0872 = true := by
  cega

/-- The tests of the fourth differences of the row `871` pass on the stored numbers of the
rows `869`, `870`, `871`, `872`, `873`. -/
theorem fourth0871 :
    fourthInner entries0869 entries0870 entries0871 entries0872 entries0873 = true := by
  cega

/-- The test `fourthTest j` passes for `864 ≤ j ≤ 871`. -/
theorem fourth108_spec (j : ℕ) (ha : 864 ≤ j) (hb : j ≤ 871) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0862_eq entries0863_eq entries0864_eq entries0865_eq entries0866_eq
      fourth0864
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0863_eq entries0864_eq entries0865_eq entries0866_eq entries0867_eq
      fourth0865
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0864_eq entries0865_eq entries0866_eq entries0867_eq entries0868_eq
      fourth0866
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0865_eq entries0866_eq entries0867_eq entries0868_eq entries0869_eq
      fourth0867
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0866_eq entries0867_eq entries0868_eq entries0869_eq entries0870_eq
      fourth0868
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0867_eq entries0868_eq entries0869_eq entries0870_eq entries0871_eq
      fourth0869
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0868_eq entries0869_eq entries0870_eq entries0871_eq entries0872_eq
      fourth0870
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0869_eq entries0870_eq entries0871_eq entries0872_eq entries0873_eq
      fourth0871

end NavierStokes.Nonuniqueness.Exact.November.Strain
