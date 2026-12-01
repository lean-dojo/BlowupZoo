/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries044
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries045
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries046
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth037

/-!
# The rows 360 to 367 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `360` to `367` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0360` to `fourth0367` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth045_spec` (one example): `fourthTest j` passes for the rows `360` to `367`.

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

/-- The tests of the fourth differences of the row `360` pass on the stored numbers of the
rows `358`, `359`, `360`, `361`, `362`. -/
theorem fourth0360 :
    fourthInner entries0358 entries0359 entries0360 entries0361 entries0362 = true := by
  cega

/-- The tests of the fourth differences of the row `361` pass on the stored numbers of the
rows `359`, `360`, `361`, `362`, `363`. -/
theorem fourth0361 :
    fourthInner entries0359 entries0360 entries0361 entries0362 entries0363 = true := by
  cega

/-- The tests of the fourth differences of the row `362` pass on the stored numbers of the
rows `360`, `361`, `362`, `363`, `364`. -/
theorem fourth0362 :
    fourthInner entries0360 entries0361 entries0362 entries0363 entries0364 = true := by
  cega

/-- The tests of the fourth differences of the row `363` pass on the stored numbers of the
rows `361`, `362`, `363`, `364`, `365`. -/
theorem fourth0363 :
    fourthInner entries0361 entries0362 entries0363 entries0364 entries0365 = true := by
  cega

/-- The tests of the fourth differences of the row `364` pass on the stored numbers of the
rows `362`, `363`, `364`, `365`, `366`. -/
theorem fourth0364 :
    fourthInner entries0362 entries0363 entries0364 entries0365 entries0366 = true := by
  cega

/-- The tests of the fourth differences of the row `365` pass on the stored numbers of the
rows `363`, `364`, `365`, `366`, `367`. -/
theorem fourth0365 :
    fourthInner entries0363 entries0364 entries0365 entries0366 entries0367 = true := by
  cega

/-- The tests of the fourth differences of the row `366` pass on the stored numbers of the
rows `364`, `365`, `366`, `367`, `368`. -/
theorem fourth0366 :
    fourthInner entries0364 entries0365 entries0366 entries0367 entries0368 = true := by
  cega

/-- The tests of the fourth differences of the row `367` pass on the stored numbers of the
rows `365`, `366`, `367`, `368`, `369`. -/
theorem fourth0367 :
    fourthInner entries0365 entries0366 entries0367 entries0368 entries0369 = true := by
  cega

/-- The test `fourthTest j` passes for `360 ≤ j ≤ 367`. -/
theorem fourth045_spec (j : ℕ) (ha : 360 ≤ j) (hb : j ≤ 367) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0358_eq entries0359_eq entries0360_eq entries0361_eq entries0362_eq
      fourth0360
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0359_eq entries0360_eq entries0361_eq entries0362_eq entries0363_eq
      fourth0361
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0360_eq entries0361_eq entries0362_eq entries0363_eq entries0364_eq
      fourth0362
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0361_eq entries0362_eq entries0363_eq entries0364_eq entries0365_eq
      fourth0363
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0362_eq entries0363_eq entries0364_eq entries0365_eq entries0366_eq
      fourth0364
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0363_eq entries0364_eq entries0365_eq entries0366_eq entries0367_eq
      fourth0365
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0364_eq entries0365_eq entries0366_eq entries0367_eq entries0368_eq
      fourth0366
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0365_eq entries0366_eq entries0367_eq entries0368_eq entries0369_eq
      fourth0367

end NavierStokes.Nonuniqueness.Exact.November.Strain
