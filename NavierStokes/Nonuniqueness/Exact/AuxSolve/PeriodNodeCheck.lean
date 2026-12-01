/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.AuxSolve.SolvePrograms
public import NavierStokes.Nonuniqueness.Exact.RowPairing.NodePrograms

/-!
# The check of a node of a period for the residual of the solve of the trial

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) is bounded
through three squared `L²` norms: of the table part `T⁰ = A⁰ + B`, of the adjoint part `A⁰` and
of the Laplacian of the stored eigenfunction. The rule in `β` is exact on the nodes of a period,
and at a node the integral in `θ` is the form of three packed rows. What does a kernel have to
test at one node, so that the three sums over the nodes are sums of stored integers?

## The idea

Two records of the row program run at the node: the record of the eigenfunction gives the
adjoint rows and the Laplacian rows, the record of the trial gives the Stokes rows, and the rows
of `T⁰` are the sums of the adjoint and the Stokes rows. The test of the node is one Boolean:
the checks of the leaves and of the derivative stages of both records, the caps of the nine
rows, and four comparisons of forms with stored integers: the form of the sum rows from above,
and from below where the integer of the weight of the node is negative (a negative weight
multiplies a lower bound of the node integral), and the forms of the adjoint rows and of the
Laplacian rows from above.

## Main results

Definitions only, for all records of the row program and all records with a moment row.

* `sumRow`: the sum of the adjoint row of one record and the Stokes row of another.
* `rowCaps`: the caps of three rows.
* `periodNodeCheck`: the test of a node.

## Relations

`RowKernel.solveLeafCheck`, `derivGuards`, `adjointRow`, `stokesRow`, `laplaceRow`
(`SolvePrograms.lean`); `RowPairing.pairForm` (`RowPairing/NodePrograms.lean`), the form of two
triples of packed rows, here on three pairs of rows. What a passing test gives is
`integral_norm_sq_le_sum_nodeUpper` (`PeriodNorm.lean`) at the three fields; the sums are added
up by `sum_nodeUpper_le_div`.

## What stays open

Nothing is proved here. The soundness of the rows is the work of `SolveRowsSound.lean`; no
record and no node is fixed here.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.AuxSolve

open CAS.Numerics
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.Exact.OddPrograms
open NavierStokes.Nonuniqueness.Exact.RowPairing

/-- The row `k` of the table part at the node `a`: the adjoint row of the field `0` of the
record `KE` plus the Stokes row of the field `0` of the record `KW`. -/
def sumRow (KE KW : RowKernel) (a k : ℕ) : ℤ := Int.add (KE.adjointRow a 0 k) (KW.stokesRow a 0 k)

/-- The sums of absolute values of the three rows `row 0`, `row 1`, `row 2`, read with the
slot width and the length of the rows of the record `K`, are at most `cap`. -/
def rowCaps (K : RowKernel) (row : ℕ → ℤ) (cap : ℕ) : Bool :=
  natAll 3 (fun k ↦ Nat.ble (zAbsSum K.base.W K.base.nX (row k)) cap)

/-- **The test of the node `a`** for the records `KE` (the eigenfunction) and `KW` (the trial),
a record `Mo` with a moment row and the window `T`: the checks of the leaves with the caps
`capD`, `capM` and the guards of the derivative stages at the width `gD` of both records; the
caps `capA`, `capL`, `capB` of the adjoint, Laplacian and Stokes rows; the form of the sum rows
is at most `thi`, and at least `tlo` if the integer `U` of the weight is negative; the forms of
the adjoint rows and of the Laplacian rows are at most `ahi` and `lhi`. -/
def periodNodeCheck (KE KW : RowKernel) (Mo : OperatorKernel) (T gD capD capM capA capL capB : ℕ)
    (U tlo thi ahi lhi : ℤ) (a : ℕ) : Bool :=
  KE.solveLeafCheck capD capM a && KE.derivGuards gD a &&
    KW.solveLeafCheck capD capM a && KW.derivGuards gD a &&
    rowCaps KE (KE.adjointRow a 0) capA && rowCaps KE (KE.laplaceRow a 0) capL &&
    rowCaps KW (KW.stokesRow a 0) capB &&
    (decide (0 ≤ U) || decide (tlo ≤ pairForm Mo T T (sumRow KE KW a) (sumRow KE KW a))) &&
    decide (pairForm Mo T T (sumRow KE KW a) (sumRow KE KW a) ≤ thi) &&
    decide (pairForm Mo T T (KE.adjointRow a 0) (KE.adjointRow a 0) ≤ ahi) &&
    decide (pairForm Mo T T (KE.laplaceRow a 0) (KE.laplaceRow a 0) ≤ lhi)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
