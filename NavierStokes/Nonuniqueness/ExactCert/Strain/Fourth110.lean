/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries109
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries110
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries111
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth102

/-!
# The rows 880 to 887 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `880` to `887` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0880` to `fourth0887` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth110_spec` (one example): `fourthTest j` passes for the rows `880` to `887`.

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

/-- The tests of the fourth differences of the row `880` pass on the stored numbers of the
rows `878`, `879`, `880`, `881`, `882`. -/
theorem fourth0880 :
    fourthInner entries0878 entries0879 entries0880 entries0881 entries0882 = true := by
  cega

/-- The tests of the fourth differences of the row `881` pass on the stored numbers of the
rows `879`, `880`, `881`, `882`, `883`. -/
theorem fourth0881 :
    fourthInner entries0879 entries0880 entries0881 entries0882 entries0883 = true := by
  cega

/-- The tests of the fourth differences of the row `882` pass on the stored numbers of the
rows `880`, `881`, `882`, `883`, `884`. -/
theorem fourth0882 :
    fourthInner entries0880 entries0881 entries0882 entries0883 entries0884 = true := by
  cega

/-- The tests of the fourth differences of the row `883` pass on the stored numbers of the
rows `881`, `882`, `883`, `884`, `885`. -/
theorem fourth0883 :
    fourthInner entries0881 entries0882 entries0883 entries0884 entries0885 = true := by
  cega

/-- The tests of the fourth differences of the row `884` pass on the stored numbers of the
rows `882`, `883`, `884`, `885`, `886`. -/
theorem fourth0884 :
    fourthInner entries0882 entries0883 entries0884 entries0885 entries0886 = true := by
  cega

/-- The tests of the fourth differences of the row `885` pass on the stored numbers of the
rows `883`, `884`, `885`, `886`, `887`. -/
theorem fourth0885 :
    fourthInner entries0883 entries0884 entries0885 entries0886 entries0887 = true := by
  cega

/-- The tests of the fourth differences of the row `886` pass on the stored numbers of the
rows `884`, `885`, `886`, `887`, `888`. -/
theorem fourth0886 :
    fourthInner entries0884 entries0885 entries0886 entries0887 entries0888 = true := by
  cega

/-- The tests of the fourth differences of the row `887` pass on the stored numbers of the
rows `885`, `886`, `887`, `888`, `889`. -/
theorem fourth0887 :
    fourthInner entries0885 entries0886 entries0887 entries0888 entries0889 = true := by
  cega

/-- The test `fourthTest j` passes for `880 ≤ j ≤ 887`. -/
theorem fourth110_spec (j : ℕ) (ha : 880 ≤ j) (hb : j ≤ 887) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0878_eq entries0879_eq entries0880_eq entries0881_eq entries0882_eq
      fourth0880
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0879_eq entries0880_eq entries0881_eq entries0882_eq entries0883_eq
      fourth0881
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0880_eq entries0881_eq entries0882_eq entries0883_eq entries0884_eq
      fourth0882
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0881_eq entries0882_eq entries0883_eq entries0884_eq entries0885_eq
      fourth0883
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0882_eq entries0883_eq entries0884_eq entries0885_eq entries0886_eq
      fourth0884
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0883_eq entries0884_eq entries0885_eq entries0886_eq entries0887_eq
      fourth0885
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0884_eq entries0885_eq entries0886_eq entries0887_eq entries0888_eq
      fourth0886
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0885_eq entries0886_eq entries0887_eq entries0888_eq entries0889_eq
      fourth0887

end NavierStokes.Nonuniqueness.Exact.November.Strain
