/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.EntryPrograms
public import NavierStokes.Nonuniqueness.ExactCert.Ball.Rows.A11
public import CAS.Numerics.ComputedLiteral
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Exact.Forcing.EntryPrograms
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Rows.A11

/-!
# The coefficient matrices of the entry `Q_11` of the November compensation matrix

## Motivation

The program of the entry rows multiplies the radial values at a node with the coefficients of
`Q_11`, rounded to the grid `2⁻⁶⁴` and packed in one whole number. Are the two stored matrices
these rounded coefficients?

## The idea

The two literals, with the angular modes in order and reversed, are computed once by compiled
code when this module is elaborated. Nothing is trusted in that step. The kernel tests each
literal: its size and its empty slots, and each of its `300` radial rows against the exact
coefficient row of the same radial mode, which it rounds and compares in a few operations on
whole numbers.

## Main results

* `entryMatA11f`, `entryMatA11t` with `_edge` and `_rows` (one example, the table `A11` of the
  November data, `cos(2lθ)` in the angle).

## Relations

The tests are level 8's `qEdgeOk` and `matrixRowCheck` of `Exact/Forcing/EntryPrograms.lean`,
with their meaning in `Exact/Forcing/EntryRows.lean` (`matrixLit_eq`). The coefficient rows are
`wideA11` of `ExactCert/Ball/Rows/A11.lean`. `EntryMatrices.lean` collects the six entries.
Level 8's twin for its March matrix is `Ball/QGram/QMatrices/`.

## What stays open

Nothing beyond the tests. Written by `Computation/Exact/generate-entry-matrices.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Ball.Pairing
open NavierStokes.Nonuniqueness.Exact.Forcing

/-- The coefficient matrix of `A11` with the columns in order, plus the bias: coefficient
`(m, n)` rounded to the grid `2 ^ (-64)` at slot `302 n + 300 - m` of width `128`, computed
during elaboration. -/
def entryMatA11f : ℕ := computed_nat% (entryMatrixNat (wideRows wideA11) false)

/-- The literal fits `45300` slots, and its slots `302 n` and `302 n + 301` are empty. -/
theorem entryMatA11f_edge : qEdgeOk entryMatA11f = true := by cega

/-- Every radial row of the literal is the rounded coefficient row of `A11`. -/
theorem entryMatA11f_rows : ∀ m : Fin 300,
    matrixRowCheck false (slot (222 * 150) m wideA11) (litRow entryMatA11f (300 - m)) = true := by
  cega [fast, batch := 30]

/-- The coefficient matrix of `A11` with the columns reversed, plus the bias: coefficient
`(m, n)` rounded to the grid `2 ^ (-64)` at slot `302 n + 300 - m` of width `128`, computed
during elaboration. -/
def entryMatA11t : ℕ := computed_nat% (entryMatrixNat (wideRows wideA11) true)

/-- The literal fits `45300` slots, and its slots `302 n` and `302 n + 301` are empty. -/
theorem entryMatA11t_edge : qEdgeOk entryMatA11t = true := by cega

/-- Every radial row of the literal is the rounded coefficient row of `A11`. -/
theorem entryMatA11t_rows : ∀ m : Fin 300,
    matrixRowCheck true (slot (222 * 150) m wideA11) (litRow entryMatA11t (300 - m)) = true := by
  cega [fast, batch := 30]

end NavierStokes.Nonuniqueness.Exact.November
