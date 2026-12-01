/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Forcing.EntryMatrices
public import NavierStokes.Nonuniqueness.Exact.Forcing.EntryRows

/-!
# The entry rows of the November compensation matrix at a node

## Motivation

At a node of the radial rule the certificate of the fields `Q ψ` of Section 4.5.1 of Hou, Wang
and Yang (arXiv:2509.25116v3, p. 43) holds six rows of integers for the entries of `Q`. How far
are the trigonometric sums of these rows from the entries of the November `Q`?

## The idea

Each of the twelve matrix literals has passed the test of its module, so it is the matrix of
the rounded coefficients of its entry. The general statement about the entry rows of an
expansion then applies to `compensation`, with the budget `12` of its coefficients.

## Main results

All for one example, the November `Q`.

* `entryMat_checked`: the literals have passed their tests.
* `entryRowCoeff`: the coefficients of the six rows at a node.
* `entryRowsAt_compensation`: at `t = u π / (2 v)`, `v > 0`, the rows `nodeEntryRows u v` are the
  packed rows of `entryRowCoeff u v`, which fit their slots, vanish past slot `600`, are
  two-sided, and whose angular sums are within `qRowsError ≤ 8 · 10⁻¹⁴` of twice the entries of
  `compensation`.

## Relations

`entryRowsAt_november`, `MatrixChecked`, `EntryRowsAt` (`Exact/Forcing/EntryRows.lean`);
`coefficientRows` (`ExactCert/Ball/Rows.lean`); the literals of `EntryMatrices/`. The node
certificates of the forcing rows use `entryRowsAt_compensation`.

## What stays open

The size of the rows at a node (the guard of `56` bits and the cap on the sum of their absolute
values) is a test of the node certificate.
Written by `Computation/Exact/generate-entry-matrices.py`; do not edit.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Ball.Pairing
open NavierStokes.Nonuniqueness.Exact.Forcing

/-- **The stored matrices are the rounded coefficients of the November `Q`**: every literal has
passed the test against the coefficient rows of its entry. -/
theorem entryMat_checked (s : Fin 6) (rev : Bool) :
    MatrixChecked (coefficientRows s) rev (entryMatLit s rev) := by
  fin_cases s <;> cases rev
  · exact MatrixChecked.of_wideRows entryMatA11f_edge entryMatA11f_rows
  · exact MatrixChecked.of_wideRows entryMatA11t_edge entryMatA11t_rows
  · exact MatrixChecked.of_wideRows entryMatA12f_edge entryMatA12f_rows
  · exact MatrixChecked.of_wideRows entryMatA12t_edge entryMatA12t_rows
  · exact MatrixChecked.of_wideRows entryMatA13f_edge entryMatA13f_rows
  · exact MatrixChecked.of_wideRows entryMatA13t_edge entryMatA13t_rows
  · exact MatrixChecked.of_wideRows entryMatA22f_edge entryMatA22f_rows
  · exact MatrixChecked.of_wideRows entryMatA22t_edge entryMatA22t_rows
  · exact MatrixChecked.of_wideRows entryMatA23f_edge entryMatA23f_rows
  · exact MatrixChecked.of_wideRows entryMatA23t_edge entryMatA23t_rows
  · exact MatrixChecked.of_wideRows entryMatA33f_edge entryMatA33f_rows
  · exact MatrixChecked.of_wideRows entryMatA33t_edge entryMatA33t_rows

/-- The coefficients of the six entry rows of the November `Q` at `t = u π / (2 v)`: `601`
slots on the grid `2 ^ (-52)` for each entry. -/
def entryRowCoeff (u v : ℕ) : Fin 6 → ℕ → ℤ :=
  nodeEntryRow radial angular (fun s ↦ numerator (coefficientRows s)) u v

/-- **The entry rows of the November `Q` at a node.** At `t = u π / (2 v)`, `v > 0`, the six
rows `nodeEntryRows u v` are the packed rows of `entryRowCoeff u v`; these fit their slots,
vanish past slot `600`, are symmetric for the cosine entries and antisymmetric for the sine
entries, and their angular sums are within `qRowsError ≤ 8 · 10⁻¹⁴` of twice the entries of
`compensation` at every angle. -/
theorem entryRowsAt_compensation {u v : ℕ} (hv : 0 < v) :
    EntryRowsAt compensation (nodeEntryRows u v) (entryRowCoeff u v) (u * Real.pi / (2 * v))
      qRowsError := by
  unfold nodeEntryRows entryRowCoeff
  exact entryRowsAt_november (u := u) entryMat_checked hv

end NavierStokes.Nonuniqueness.Exact.November
