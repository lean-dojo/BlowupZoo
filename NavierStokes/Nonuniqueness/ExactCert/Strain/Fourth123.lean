/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries122
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries123
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries124
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth115

/-!
# The rows 984 to 991 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `984` to `991` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0984` to `fourth0991` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth123_spec` (one example): `fourthTest j` passes for the rows `984` to `991`.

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

/-- The tests of the fourth differences of the row `984` pass on the stored numbers of the
rows `982`, `983`, `984`, `985`, `986`. -/
theorem fourth0984 :
    fourthInner entries0982 entries0983 entries0984 entries0985 entries0986 = true := by
  cega

/-- The tests of the fourth differences of the row `985` pass on the stored numbers of the
rows `983`, `984`, `985`, `986`, `987`. -/
theorem fourth0985 :
    fourthInner entries0983 entries0984 entries0985 entries0986 entries0987 = true := by
  cega

/-- The tests of the fourth differences of the row `986` pass on the stored numbers of the
rows `984`, `985`, `986`, `987`, `988`. -/
theorem fourth0986 :
    fourthInner entries0984 entries0985 entries0986 entries0987 entries0988 = true := by
  cega

/-- The tests of the fourth differences of the row `987` pass on the stored numbers of the
rows `985`, `986`, `987`, `988`, `989`. -/
theorem fourth0987 :
    fourthInner entries0985 entries0986 entries0987 entries0988 entries0989 = true := by
  cega

/-- The tests of the fourth differences of the row `988` pass on the stored numbers of the
rows `986`, `987`, `988`, `989`, `990`. -/
theorem fourth0988 :
    fourthInner entries0986 entries0987 entries0988 entries0989 entries0990 = true := by
  cega

/-- The tests of the fourth differences of the row `989` pass on the stored numbers of the
rows `987`, `988`, `989`, `990`, `991`. -/
theorem fourth0989 :
    fourthInner entries0987 entries0988 entries0989 entries0990 entries0991 = true := by
  cega

/-- The tests of the fourth differences of the row `990` pass on the stored numbers of the
rows `988`, `989`, `990`, `991`, `992`. -/
theorem fourth0990 :
    fourthInner entries0988 entries0989 entries0990 entries0991 entries0992 = true := by
  cega

/-- The tests of the fourth differences of the row `991` pass on the stored numbers of the
rows `989`, `990`, `991`, `992`, `993`. -/
theorem fourth0991 :
    fourthInner entries0989 entries0990 entries0991 entries0992 entries0993 = true := by
  cega

/-- The test `fourthTest j` passes for `984 ≤ j ≤ 991`. -/
theorem fourth123_spec (j : ℕ) (ha : 984 ≤ j) (hb : j ≤ 991) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0982_eq entries0983_eq entries0984_eq entries0985_eq entries0986_eq
      fourth0984
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0983_eq entries0984_eq entries0985_eq entries0986_eq entries0987_eq
      fourth0985
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0984_eq entries0985_eq entries0986_eq entries0987_eq entries0988_eq
      fourth0986
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0985_eq entries0986_eq entries0987_eq entries0988_eq entries0989_eq
      fourth0987
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0986_eq entries0987_eq entries0988_eq entries0989_eq entries0990_eq
      fourth0988
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0987_eq entries0988_eq entries0989_eq entries0990_eq entries0991_eq
      fourth0989
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0988_eq entries0989_eq entries0990_eq entries0991_eq entries0992_eq
      fourth0990
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0989_eq entries0990_eq entries0991_eq entries0992_eq entries0993_eq
      fourth0991

end NavierStokes.Nonuniqueness.Exact.November.Strain
