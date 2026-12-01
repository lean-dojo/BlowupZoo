/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries022
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries023
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries024
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth015

/-!
# The rows 184 to 191 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `184` to `191` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0184` to `fourth0191` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth023_spec` (one example): `fourthTest j` passes for the rows `184` to `191`.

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

/-- The tests of the fourth differences of the row `184` pass on the stored numbers of the
rows `182`, `183`, `184`, `185`, `186`. -/
theorem fourth0184 :
    fourthInner entries0182 entries0183 entries0184 entries0185 entries0186 = true := by
  cega

/-- The tests of the fourth differences of the row `185` pass on the stored numbers of the
rows `183`, `184`, `185`, `186`, `187`. -/
theorem fourth0185 :
    fourthInner entries0183 entries0184 entries0185 entries0186 entries0187 = true := by
  cega

/-- The tests of the fourth differences of the row `186` pass on the stored numbers of the
rows `184`, `185`, `186`, `187`, `188`. -/
theorem fourth0186 :
    fourthInner entries0184 entries0185 entries0186 entries0187 entries0188 = true := by
  cega

/-- The tests of the fourth differences of the row `187` pass on the stored numbers of the
rows `185`, `186`, `187`, `188`, `189`. -/
theorem fourth0187 :
    fourthInner entries0185 entries0186 entries0187 entries0188 entries0189 = true := by
  cega

/-- The tests of the fourth differences of the row `188` pass on the stored numbers of the
rows `186`, `187`, `188`, `189`, `190`. -/
theorem fourth0188 :
    fourthInner entries0186 entries0187 entries0188 entries0189 entries0190 = true := by
  cega

/-- The tests of the fourth differences of the row `189` pass on the stored numbers of the
rows `187`, `188`, `189`, `190`, `191`. -/
theorem fourth0189 :
    fourthInner entries0187 entries0188 entries0189 entries0190 entries0191 = true := by
  cega

/-- The tests of the fourth differences of the row `190` pass on the stored numbers of the
rows `188`, `189`, `190`, `191`, `192`. -/
theorem fourth0190 :
    fourthInner entries0188 entries0189 entries0190 entries0191 entries0192 = true := by
  cega

/-- The tests of the fourth differences of the row `191` pass on the stored numbers of the
rows `189`, `190`, `191`, `192`, `193`. -/
theorem fourth0191 :
    fourthInner entries0189 entries0190 entries0191 entries0192 entries0193 = true := by
  cega

/-- The test `fourthTest j` passes for `184 ≤ j ≤ 191`. -/
theorem fourth023_spec (j : ℕ) (ha : 184 ≤ j) (hb : j ≤ 191) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0182_eq entries0183_eq entries0184_eq entries0185_eq entries0186_eq
      fourth0184
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0183_eq entries0184_eq entries0185_eq entries0186_eq entries0187_eq
      fourth0185
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0184_eq entries0185_eq entries0186_eq entries0187_eq entries0188_eq
      fourth0186
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0185_eq entries0186_eq entries0187_eq entries0188_eq entries0189_eq
      fourth0187
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0186_eq entries0187_eq entries0188_eq entries0189_eq entries0190_eq
      fourth0188
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0187_eq entries0188_eq entries0189_eq entries0190_eq entries0191_eq
      fourth0189
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0188_eq entries0189_eq entries0190_eq entries0191_eq entries0192_eq
      fourth0190
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0189_eq entries0190_eq entries0191_eq entries0192_eq entries0193_eq
      fourth0191

end NavierStokes.Nonuniqueness.Exact.November.Strain
