/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.EntryPrograms
public import NavierStokes.Nonuniqueness.ExactCert.Ball.Rows.A22
public import CAS.Numerics.ComputedLiteral
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Exact.Forcing.EntryPrograms
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Rows.A22

/-!
# The coefficient matrices of the entry `Q_22` of the November compensation matrix

## Motivation

The program of the entry rows multiplies the radial values at a node with the coefficients of
`Q_22`, rounded to the grid `2⁻⁶⁴` and packed in one whole number. Are the two stored matrices
these rounded coefficients?

## The idea

The two literals, with the angular modes in order and reversed, are computed once by compiled
code when this module is elaborated. Nothing is trusted in that step. The kernel tests each
literal: its size and its empty slots, and each of its `300` radial rows against the exact
coefficient row of the same radial mode, which it rounds and compares in a few operations on
whole numbers.

## Main results

* `entryMatA22f`, `entryMatA22t` with `_edge` and `_rows` (one example, the table `A22` of the
  November data, `cos(2lθ)` in the angle).

## Relations

The tests are level 8's `qEdgeOk` and `matrixRowCheck` of `Exact/Forcing/EntryPrograms.lean`,
with their meaning in `Exact/Forcing/EntryRows.lean` (`matrixLit_eq`). The coefficient rows are
`wideA22` of `ExactCert/Ball/Rows/A22.lean`. `EntryMatrices.lean` collects the six entries.
Level 8's twin for its March matrix is `Ball/QGram/QMatrices/`.

## What stays open

Nothing beyond the tests. Written by `Computation/Exact/generate-entry-matrices.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Ball.Pairing
open NavierStokes.Nonuniqueness.Exact.Forcing

/-- The coefficient matrix of `A22` with the columns in order, plus the bias: coefficient
`(m, n)` rounded to the grid `2 ^ (-64)` at slot `302 n + 300 - m` of width `128`, computed
during elaboration. -/
def entryMatA22f : ℕ := computed_nat% (entryMatrixNat (wideRows wideA22) false)

/-- The literal fits `45300` slots, and its slots `302 n` and `302 n + 301` are empty. -/
theorem entryMatA22f_edge : qEdgeOk entryMatA22f = true := by cega

/-- Every radial row of the literal is the rounded coefficient row of `A22`. -/
theorem entryMatA22f_rows : ∀ m : Fin 300,
    matrixRowCheck false (slot (222 * 150) m wideA22) (litRow entryMatA22f (300 - m)) = true := by
  cega [fast, batch := 30]

/-- The coefficient matrix of `A22` with the columns reversed, plus the bias: coefficient
`(m, n)` rounded to the grid `2 ^ (-64)` at slot `302 n + 300 - m` of width `128`, computed
during elaboration. -/
def entryMatA22t : ℕ := computed_nat% (entryMatrixNat (wideRows wideA22) true)

/-- The literal fits `45300` slots, and its slots `302 n` and `302 n + 301` are empty. -/
theorem entryMatA22t_edge : qEdgeOk entryMatA22t = true := by cega

/-- Every radial row of the literal is the rounded coefficient row of `A22`. -/
theorem entryMatA22t_rows : ∀ m : Fin 300,
    matrixRowCheck true (slot (222 * 150) m wideA22) (litRow entryMatA22t (300 - m)) = true := by
  cega [fast, batch := 30]

end NavierStokes.Nonuniqueness.Exact.November
