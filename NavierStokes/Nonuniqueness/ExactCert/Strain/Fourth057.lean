/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries056
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries057
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries058
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth049

/-!
# The rows 456 to 463 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `456` to `463` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0456` to `fourth0463` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth057_spec` (one example): `fourthTest j` passes for the rows `456` to `463`.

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

/-- The tests of the fourth differences of the row `456` pass on the stored numbers of the
rows `454`, `455`, `456`, `457`, `458`. -/
theorem fourth0456 :
    fourthInner entries0454 entries0455 entries0456 entries0457 entries0458 = true := by
  cega

/-- The tests of the fourth differences of the row `457` pass on the stored numbers of the
rows `455`, `456`, `457`, `458`, `459`. -/
theorem fourth0457 :
    fourthInner entries0455 entries0456 entries0457 entries0458 entries0459 = true := by
  cega

/-- The tests of the fourth differences of the row `458` pass on the stored numbers of the
rows `456`, `457`, `458`, `459`, `460`. -/
theorem fourth0458 :
    fourthInner entries0456 entries0457 entries0458 entries0459 entries0460 = true := by
  cega

/-- The tests of the fourth differences of the row `459` pass on the stored numbers of the
rows `457`, `458`, `459`, `460`, `461`. -/
theorem fourth0459 :
    fourthInner entries0457 entries0458 entries0459 entries0460 entries0461 = true := by
  cega

/-- The tests of the fourth differences of the row `460` pass on the stored numbers of the
rows `458`, `459`, `460`, `461`, `462`. -/
theorem fourth0460 :
    fourthInner entries0458 entries0459 entries0460 entries0461 entries0462 = true := by
  cega

/-- The tests of the fourth differences of the row `461` pass on the stored numbers of the
rows `459`, `460`, `461`, `462`, `463`. -/
theorem fourth0461 :
    fourthInner entries0459 entries0460 entries0461 entries0462 entries0463 = true := by
  cega

/-- The tests of the fourth differences of the row `462` pass on the stored numbers of the
rows `460`, `461`, `462`, `463`, `464`. -/
theorem fourth0462 :
    fourthInner entries0460 entries0461 entries0462 entries0463 entries0464 = true := by
  cega

/-- The tests of the fourth differences of the row `463` pass on the stored numbers of the
rows `461`, `462`, `463`, `464`, `465`. -/
theorem fourth0463 :
    fourthInner entries0461 entries0462 entries0463 entries0464 entries0465 = true := by
  cega

/-- The test `fourthTest j` passes for `456 ≤ j ≤ 463`. -/
theorem fourth057_spec (j : ℕ) (ha : 456 ≤ j) (hb : j ≤ 463) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0454_eq entries0455_eq entries0456_eq entries0457_eq entries0458_eq
      fourth0456
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0455_eq entries0456_eq entries0457_eq entries0458_eq entries0459_eq
      fourth0457
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0456_eq entries0457_eq entries0458_eq entries0459_eq entries0460_eq
      fourth0458
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0457_eq entries0458_eq entries0459_eq entries0460_eq entries0461_eq
      fourth0459
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0458_eq entries0459_eq entries0460_eq entries0461_eq entries0462_eq
      fourth0460
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0459_eq entries0460_eq entries0461_eq entries0462_eq entries0463_eq
      fourth0461
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0460_eq entries0461_eq entries0462_eq entries0463_eq entries0464_eq
      fourth0462
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0461_eq entries0462_eq entries0463_eq entries0464_eq entries0465_eq
      fourth0463

end NavierStokes.Nonuniqueness.Exact.November.Strain
