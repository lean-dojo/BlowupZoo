/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries054
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries055
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries056
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth047

/-!
# The rows 440 to 447 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `440` to `447` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0440` to `fourth0447` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth055_spec` (one example): `fourthTest j` passes for the rows `440` to `447`.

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

/-- The tests of the fourth differences of the row `440` pass on the stored numbers of the
rows `438`, `439`, `440`, `441`, `442`. -/
theorem fourth0440 :
    fourthInner entries0438 entries0439 entries0440 entries0441 entries0442 = true := by
  cega

/-- The tests of the fourth differences of the row `441` pass on the stored numbers of the
rows `439`, `440`, `441`, `442`, `443`. -/
theorem fourth0441 :
    fourthInner entries0439 entries0440 entries0441 entries0442 entries0443 = true := by
  cega

/-- The tests of the fourth differences of the row `442` pass on the stored numbers of the
rows `440`, `441`, `442`, `443`, `444`. -/
theorem fourth0442 :
    fourthInner entries0440 entries0441 entries0442 entries0443 entries0444 = true := by
  cega

/-- The tests of the fourth differences of the row `443` pass on the stored numbers of the
rows `441`, `442`, `443`, `444`, `445`. -/
theorem fourth0443 :
    fourthInner entries0441 entries0442 entries0443 entries0444 entries0445 = true := by
  cega

/-- The tests of the fourth differences of the row `444` pass on the stored numbers of the
rows `442`, `443`, `444`, `445`, `446`. -/
theorem fourth0444 :
    fourthInner entries0442 entries0443 entries0444 entries0445 entries0446 = true := by
  cega

/-- The tests of the fourth differences of the row `445` pass on the stored numbers of the
rows `443`, `444`, `445`, `446`, `447`. -/
theorem fourth0445 :
    fourthInner entries0443 entries0444 entries0445 entries0446 entries0447 = true := by
  cega

/-- The tests of the fourth differences of the row `446` pass on the stored numbers of the
rows `444`, `445`, `446`, `447`, `448`. -/
theorem fourth0446 :
    fourthInner entries0444 entries0445 entries0446 entries0447 entries0448 = true := by
  cega

/-- The tests of the fourth differences of the row `447` pass on the stored numbers of the
rows `445`, `446`, `447`, `448`, `449`. -/
theorem fourth0447 :
    fourthInner entries0445 entries0446 entries0447 entries0448 entries0449 = true := by
  cega

/-- The test `fourthTest j` passes for `440 ≤ j ≤ 447`. -/
theorem fourth055_spec (j : ℕ) (ha : 440 ≤ j) (hb : j ≤ 447) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0438_eq entries0439_eq entries0440_eq entries0441_eq entries0442_eq
      fourth0440
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0439_eq entries0440_eq entries0441_eq entries0442_eq entries0443_eq
      fourth0441
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0440_eq entries0441_eq entries0442_eq entries0443_eq entries0444_eq
      fourth0442
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0441_eq entries0442_eq entries0443_eq entries0444_eq entries0445_eq
      fourth0443
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0442_eq entries0443_eq entries0444_eq entries0445_eq entries0446_eq
      fourth0444
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0443_eq entries0444_eq entries0445_eq entries0446_eq entries0447_eq
      fourth0445
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0444_eq entries0445_eq entries0446_eq entries0447_eq entries0448_eq
      fourth0446
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0445_eq entries0446_eq entries0447_eq entries0448_eq entries0449_eq
      fourth0447

end NavierStokes.Nonuniqueness.Exact.November.Strain
