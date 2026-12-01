/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries110
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries111
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries112
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Fourth103

/-!
# The rows 888 to 895 of the mesh: the fourth differences of the frame matrix of `∇Ū`

## Motivation

Do the tests of the fourth differences pass at the rows `888` to `895` of the mesh
`β_j = j π / 2820`?

## The idea

The kernel reads the stored numbers of a row, of its two neighbours and of the rows two below and
two above, and compares the fourth differences of the six entries across the rows and along the row,
and their mixed differences, with their bounds. Beyond the two ends of the mesh the row is the
reflected one. Each row has its own theorem, so the kernel frees its work after every row. The
module imports the `Fourth` module 8 places before it only to be built after it, so that a build
runs at most 8 of these modules at a time.

## Main results

* `fourth0888` to `fourth0895` (one example, the November profile): the tests of each
  row pass on the stored numbers.
* `fourth111_spec` (one example): `fourthTest j` passes for the rows `888` to `895`.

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

/-- The tests of the fourth differences of the row `888` pass on the stored numbers of the
rows `886`, `887`, `888`, `889`, `890`. -/
theorem fourth0888 :
    fourthInner entries0886 entries0887 entries0888 entries0889 entries0890 = true := by
  cega

/-- The tests of the fourth differences of the row `889` pass on the stored numbers of the
rows `887`, `888`, `889`, `890`, `891`. -/
theorem fourth0889 :
    fourthInner entries0887 entries0888 entries0889 entries0890 entries0891 = true := by
  cega

/-- The tests of the fourth differences of the row `890` pass on the stored numbers of the
rows `888`, `889`, `890`, `891`, `892`. -/
theorem fourth0890 :
    fourthInner entries0888 entries0889 entries0890 entries0891 entries0892 = true := by
  cega

/-- The tests of the fourth differences of the row `891` pass on the stored numbers of the
rows `889`, `890`, `891`, `892`, `893`. -/
theorem fourth0891 :
    fourthInner entries0889 entries0890 entries0891 entries0892 entries0893 = true := by
  cega

/-- The tests of the fourth differences of the row `892` pass on the stored numbers of the
rows `890`, `891`, `892`, `893`, `894`. -/
theorem fourth0892 :
    fourthInner entries0890 entries0891 entries0892 entries0893 entries0894 = true := by
  cega

/-- The tests of the fourth differences of the row `893` pass on the stored numbers of the
rows `891`, `892`, `893`, `894`, `895`. -/
theorem fourth0893 :
    fourthInner entries0891 entries0892 entries0893 entries0894 entries0895 = true := by
  cega

/-- The tests of the fourth differences of the row `894` pass on the stored numbers of the
rows `892`, `893`, `894`, `895`, `896`. -/
theorem fourth0894 :
    fourthInner entries0892 entries0893 entries0894 entries0895 entries0896 = true := by
  cega

/-- The tests of the fourth differences of the row `895` pass on the stored numbers of the
rows `893`, `894`, `895`, `896`, `897`. -/
theorem fourth0895 :
    fourthInner entries0893 entries0894 entries0895 entries0896 entries0897 = true := by
  cega

/-- The test `fourthTest j` passes for `888 ≤ j ≤ 895`. -/
theorem fourth111_spec (j : ℕ) (ha : 888 ≤ j) (hb : j ≤ 895) : fourthTest j = true := by
  interval_cases j
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0886_eq entries0887_eq entries0888_eq entries0889_eq entries0890_eq
      fourth0888
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0887_eq entries0888_eq entries0889_eq entries0890_eq entries0891_eq
      fourth0889
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0888_eq entries0889_eq entries0890_eq entries0891_eq entries0892_eq
      fourth0890
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0889_eq entries0890_eq entries0891_eq entries0892_eq entries0893_eq
      fourth0891
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0890_eq entries0891_eq entries0892_eq entries0893_eq entries0894_eq
      fourth0892
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0891_eq entries0892_eq entries0893_eq entries0894_eq entries0895_eq
      fourth0893
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0892_eq entries0893_eq entries0894_eq entries0895_eq entries0896_eq
      fourth0894
  · exact fourthTest_of (by decide) (by decide) (by decide) (by decide)
      entries0893_eq entries0894_eq entries0895_eq entries0896_eq entries0897_eq
      fourth0895

end NavierStokes.Nonuniqueness.Exact.November.Strain
