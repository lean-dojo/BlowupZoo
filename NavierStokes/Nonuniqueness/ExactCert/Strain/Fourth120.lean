/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries119
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries120
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries121
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth112

/-!
# The rows 960 to 967 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `960` to `967` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0960` to `fourth0967` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth120_spec` (one example): `fourthTest j` passes for the rows `960` to `967`.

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

/-- The tests of the fourth differences of the row `960` pass on the stored numbers of the
rows `958`, `959`, `960`, `961`, `962`. -/
theorem fourth0960 :
    fourthInner entries0958 entries0959 entries0960 entries0961 entries0962 = true := by
  cega

/-- The tests of the fourth differences of the row `961` pass on the stored numbers of the
rows `959`, `960`, `961`, `962`, `963`. -/
theorem fourth0961 :
    fourthInner entries0959 entries0960 entries0961 entries0962 entries0963 = true := by
  cega

/-- The tests of the fourth differences of the row `962` pass on the stored numbers of the
rows `960`, `961`, `962`, `963`, `964`. -/
theorem fourth0962 :
    fourthInner entries0960 entries0961 entries0962 entries0963 entries0964 = true := by
  cega

/-- The tests of the fourth differences of the row `963` pass on the stored numbers of the
rows `961`, `962`, `963`, `964`, `965`. -/
theorem fourth0963 :
    fourthInner entries0961 entries0962 entries0963 entries0964 entries0965 = true := by
  cega

/-- The tests of the fourth differences of the row `964` pass on the stored numbers of the
rows `962`, `963`, `964`, `965`, `966`. -/
theorem fourth0964 :
    fourthInner entries0962 entries0963 entries0964 entries0965 entries0966 = true := by
  cega

/-- The tests of the fourth differences of the row `965` pass on the stored numbers of the
rows `963`, `964`, `965`, `966`, `967`. -/
theorem fourth0965 :
    fourthInner entries0963 entries0964 entries0965 entries0966 entries0967 = true := by
  cega

/-- The tests of the fourth differences of the row `966` pass on the stored numbers of the
rows `964`, `965`, `966`, `967`, `968`. -/
theorem fourth0966 :
    fourthInner entries0964 entries0965 entries0966 entries0967 entries0968 = true := by
  cega

/-- The tests of the fourth differences of the row `967` pass on the stored numbers of the
rows `965`, `966`, `967`, `968`, `969`. -/
theorem fourth0967 :
    fourthInner entries0965 entries0966 entries0967 entries0968 entries0969 = true := by
  cega

/-- The test `fourthTest j` passes for `960 ≤ j ≤ 967`. -/
theorem fourth120_spec (j : ℕ) (ha : 960 ≤ j) (hb : j ≤ 967) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0958_eq entries0959_eq entries0960_eq entries0961_eq entries0962_eq
      fourth0960
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0959_eq entries0960_eq entries0961_eq entries0962_eq entries0963_eq
      fourth0961
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0960_eq entries0961_eq entries0962_eq entries0963_eq entries0964_eq
      fourth0962
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0961_eq entries0962_eq entries0963_eq entries0964_eq entries0965_eq
      fourth0963
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0962_eq entries0963_eq entries0964_eq entries0965_eq entries0966_eq
      fourth0964
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0963_eq entries0964_eq entries0965_eq entries0966_eq entries0967_eq
      fourth0965
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0964_eq entries0965_eq entries0966_eq entries0967_eq entries0968_eq
      fourth0966
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0965_eq entries0966_eq entries0967_eq entries0968_eq entries0969_eq
      fourth0967

end NavierStokes.Nonuniqueness.Exact.November.Strain
