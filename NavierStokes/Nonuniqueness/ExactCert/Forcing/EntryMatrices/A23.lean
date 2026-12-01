/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.EntryPrograms
public import NavierStokes.Nonuniqueness.ExactCert.Ball.Rows.A23
public import CAS.Numerics.ComputedLiteral
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Exact.Forcing.EntryPrograms
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Rows.A23

/-!
# The coefficient matrices of the entry `Q_23` of the November compensation matrix

## Motivation

The program of the entry rows multiplies the radial values at a node with the coefficients of
`Q_23`, rounded to the grid `2⁻⁶⁴` and packed in one whole number. Are the two stored matrices
these rounded coefficients?

## The idea

The two literals, with the angular modes in order and reversed, are computed once by compiled
code when this module is elaborated. Nothing is trusted in that step. The kernel tests each
literal: its size and its empty slots, and each of its `300` radial rows against the exact
coefficient row of the same radial mode, which it rounds and compares in a few operations on
whole numbers.

## Main results

* `entryMatA23f`, `entryMatA23t` with `_edge` and `_rows` (one example, the table `A23` of the
  November data, `cos((2l+1)θ)` in the angle).

## Relations

The tests are level 8's `qEdgeOk` and `matrixRowCheck` of `Exact/Forcing/EntryPrograms.lean`,
with their meaning in `Exact/Forcing/EntryRows.lean` (`matrixLit_eq`). The coefficient rows are
`wideA23` of `ExactCert/Ball/Rows/A23.lean`. `EntryMatrices.lean` collects the six entries.
Level 8's twin for its March matrix is `Ball/QGram/QMatrices/`.

## What stays open

Nothing beyond the tests. Written by `Computation/Exact/generate-entry-matrices.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Ball.Pairing
open NavierStokes.Nonuniqueness.Exact.Forcing

/-- The coefficient matrix of `A23` with the columns in order, plus the bias: coefficient
`(m, n)` rounded to the grid `2 ^ (-64)` at slot `302 n + 300 - m` of width `128`, computed
during elaboration. -/
def entryMatA23f : ℕ := computed_nat% (entryMatrixNat (wideRows wideA23) false)

/-- The literal fits `45300` slots, and its slots `302 n` and `302 n + 301` are empty. -/
theorem entryMatA23f_edge : qEdgeOk entryMatA23f = true := by cega

/-- Every radial row of the literal is the rounded coefficient row of `A23`. -/
theorem entryMatA23f_rows : ∀ m : Fin 300,
    matrixRowCheck false (slot (222 * 150) m wideA23) (litRow entryMatA23f (300 - m)) = true := by
  cega [fast, batch := 30]

/-- The coefficient matrix of `A23` with the columns reversed, plus the bias: coefficient
`(m, n)` rounded to the grid `2 ^ (-64)` at slot `302 n + 300 - m` of width `128`, computed
during elaboration. -/
def entryMatA23t : ℕ := computed_nat% (entryMatrixNat (wideRows wideA23) true)

/-- The literal fits `45300` slots, and its slots `302 n` and `302 n + 301` are empty. -/
theorem entryMatA23t_edge : qEdgeOk entryMatA23t = true := by cega

/-- Every radial row of the literal is the rounded coefficient row of `A23`. -/
theorem entryMatA23t_rows : ∀ m : Fin 300,
    matrixRowCheck true (slot (222 * 150) m wideA23) (litRow entryMatA23t (300 - m)) = true := by
  cega [fast, batch := 30]

end NavierStokes.Nonuniqueness.Exact.November
