/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamField
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamProfile0
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamProfile1
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamProfile2
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamProfile3
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamProfile4
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamProfile5
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamProfile6
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.Press
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.Moment

/-!
# The check and the stored value of a row of the operator family

## Motivation

The norm over `ℝ³` of the operator part of each residual less its stored table, for
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
is a sum over the 1411 rows of the mesh `1410`. Which statement does the kernel check at a row,
with the stored literals?

## The idea

`opRowCheckAt a S` is `opRowCheckOf` of `Exact/InverseResidual/NovemberOperator.lean` with the
literals of this family: it tests the guards of the scalars, the caps of the leaves and of the
rows of every field, and compares the three forms of every field with the signed slots of `S`.
`opRowSumsAt a` is the value that compiled code computes for `S`, and `opRowBatchAt a₀ n` holds
these values for `n` consecutive rows, so that compiled code reads the stored rows into arrays
once for a module.

## Main results

Definitions only (one example, the November data).

* `opLamP f`: the literal of the angular rows of the family `f` of the profile.
* `opRowCheckAt`, `opRowSumsAt`, `opRowBatchAt`: the check of a row, its stored value, and the
  stored values of consecutive rows in one number.

## Relations

`opRowCheckOf`, `opRowSumsOf` (`Exact/InverseResidual/NovemberOperator.lean`); the literals
`opLamF`, `opLamP0` to `opLamP6`, `opPressLit`, `opMomentLit` of this family. The modules
`Rows000.lean` to `Rows176.lean` apply the check to every row.

## What stays open

Nothing is proved here. That a passed check bounds the three forms of the exact rows is
`November.opRowBound_of_rowsNear` (`RowBound.lean`) with `November.opRowsNear`
(`EvenResidualBound.lean`). Written by `Computation/Exact/generate-operator-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The literal of the angular rows of the family `f` of the profile. -/
def opLamP (f : ℕ) : ℕ :=
  cond (Nat.beq f 0) opLamP0 <|
  cond (Nat.beq f 1) opLamP1 <|
  cond (Nat.beq f 2) opLamP2 <|
  cond (Nat.beq f 3) opLamP3 <|
  cond (Nat.beq f 4) opLamP4 <|
  cond (Nat.beq f 5) opLamP5 <|
  opLamP6

/-- The check of the row `a` of the mesh `1410` against the stored value `S`. -/
def opRowCheckAt (a S : ℕ) : Bool := opRowCheckOf opLamF opLamP opPressLit opMomentLit a S

/-- The stored value of the row `a`: `54` signed slots of width `256`, for compiled code. -/
def opRowSumsAt (a : ℕ) : ℕ := opRowSumsOf opLamF opLamP opPressLit opMomentLit a

/-- The stored values of the rows `a₀, …, a₀ + n - 1`, one after the other in slots of
`256 * 54` bits, for compiled code. -/
def opRowBatchAt (a₀ n : ℕ) : ℕ := opRowBatchOf opLamF opLamP opPressLit opMomentLit a₀ n

end NavierStokes.Nonuniqueness.Exact.November
