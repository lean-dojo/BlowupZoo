/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries007
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries008
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries009
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth000

/-!
# The rows 64 to 71 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `64` to `71` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0064` to `fourth0071` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth008_spec` (one example): `fourthTest j` passes for the rows `64` to `71`.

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

/-- The tests of the fourth differences of the row `64` pass on the stored numbers of the
rows `62`, `63`, `64`, `65`, `66`. -/
theorem fourth0064 :
    fourthInner entries0062 entries0063 entries0064 entries0065 entries0066 = true := by
  cega

/-- The tests of the fourth differences of the row `65` pass on the stored numbers of the
rows `63`, `64`, `65`, `66`, `67`. -/
theorem fourth0065 :
    fourthInner entries0063 entries0064 entries0065 entries0066 entries0067 = true := by
  cega

/-- The tests of the fourth differences of the row `66` pass on the stored numbers of the
rows `64`, `65`, `66`, `67`, `68`. -/
theorem fourth0066 :
    fourthInner entries0064 entries0065 entries0066 entries0067 entries0068 = true := by
  cega

/-- The tests of the fourth differences of the row `67` pass on the stored numbers of the
rows `65`, `66`, `67`, `68`, `69`. -/
theorem fourth0067 :
    fourthInner entries0065 entries0066 entries0067 entries0068 entries0069 = true := by
  cega

/-- The tests of the fourth differences of the row `68` pass on the stored numbers of the
rows `66`, `67`, `68`, `69`, `70`. -/
theorem fourth0068 :
    fourthInner entries0066 entries0067 entries0068 entries0069 entries0070 = true := by
  cega

/-- The tests of the fourth differences of the row `69` pass on the stored numbers of the
rows `67`, `68`, `69`, `70`, `71`. -/
theorem fourth0069 :
    fourthInner entries0067 entries0068 entries0069 entries0070 entries0071 = true := by
  cega

/-- The tests of the fourth differences of the row `70` pass on the stored numbers of the
rows `68`, `69`, `70`, `71`, `72`. -/
theorem fourth0070 :
    fourthInner entries0068 entries0069 entries0070 entries0071 entries0072 = true := by
  cega

/-- The tests of the fourth differences of the row `71` pass on the stored numbers of the
rows `69`, `70`, `71`, `72`, `73`. -/
theorem fourth0071 :
    fourthInner entries0069 entries0070 entries0071 entries0072 entries0073 = true := by
  cega

/-- The test `fourthTest j` passes for `64 ≤ j ≤ 71`. -/
theorem fourth008_spec (j : ℕ) (ha : 64 ≤ j) (hb : j ≤ 71) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0062_eq entries0063_eq entries0064_eq entries0065_eq entries0066_eq
      fourth0064
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0063_eq entries0064_eq entries0065_eq entries0066_eq entries0067_eq
      fourth0065
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0064_eq entries0065_eq entries0066_eq entries0067_eq entries0068_eq
      fourth0066
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0065_eq entries0066_eq entries0067_eq entries0068_eq entries0069_eq
      fourth0067
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0066_eq entries0067_eq entries0068_eq entries0069_eq entries0070_eq
      fourth0068
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0067_eq entries0068_eq entries0069_eq entries0070_eq entries0071_eq
      fourth0069
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0068_eq entries0069_eq entries0070_eq entries0071_eq entries0072_eq
      fourth0070
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0069_eq entries0070_eq entries0071_eq entries0072_eq entries0073_eq
      fourth0071

end NavierStokes.Nonuniqueness.Exact.November.Strain
