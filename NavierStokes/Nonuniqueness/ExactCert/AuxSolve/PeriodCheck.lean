/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.AuxSolve.PeriodNodeCheck
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.TrigTable2008Data
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.Records
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.Instance

/-!
# The test of a node of the mesh 2008 for the residual of the solve of the trial

## Motivation

The three norms that bound the residual of the solve of (4.87) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) are sums over the 8032 nodes `a π / 4016` of a period. Which
records, caps and stored numbers does the test of a node use for the November data?

## The idea

The record of the stored eigenfunction runs at the multiplier `λ_w` of the trial, which is
`-1419878944274035 / 2^49` exactly, and the record of the trial at the integer
`1069311637092758433` over `2^62`, the mass weight `η = 23187/100000` rounded down to that grid.
The words of the nodes are those of the table of the mesh 2008. A node has four stored words
of 64 bits, in units of `2^480` of the grid `22⁴ · 2^524` of the forms: a lower and an upper
bound of the form of the rows of `T⁰`, and upper bounds of the forms of the adjoint rows and of
the Laplacian rows. The words of 32 consecutive nodes are one list, kept in the module that
checks those nodes, so that a changed word rebuilds one module.

## Main results

Definitions only, one example: the November data at the mesh 2008.

* `solveEigenKernel`, `solveTrialKernel`: the two records.
* `periodWord`, `periodBound`: the stored words of a node in the list of its block, and the
  integers they stand for.
* `periodWeight`: the integer of the upper end of the weight of a node.
* `periodNodeOk`: the test of a node with the list of its block.

## Relations

`AuxSolve.periodNodeCheck` (`Exact/AuxSolve/PeriodNodeCheck.lean`); `eigenRowKernel`,
`auxiliaryRowKernel` (`ExactCert/OddPrograms/Records.lean`); `November.opKernel`, the record
with the moment row on the window `2002`; `EigenResidual.eigenWeightUpperIntPair`, the stored
upper ends of the 8032 weights over `EigenResidual.eigenWeightDen`;
`EigenResidual.trigTableLiteral2008`. The caps: `2^92` and `2^240` for the derivative and the
mass leaves, `2^231` for the adjoint and the Stokes rows, `2^230` for the Laplacian rows; the
guards of the derivative stages at the width `96`. In floating point the leaves reach `2^84`
and `2^227.6`, the rows `2^229.5`, and the derivative stages `2^86.9`, over all nodes.

## What stays open

Nothing is proved here: the modules `PeriodNodes*` check the nodes, and what a passing test
gives is stated with the soundness of the rows.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.AuxSolve

open CAS.Numerics
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.Exact.OddPrograms

/-- The record of the stored eigenfunction at the mesh 2008 and the multiplier of the trial,
`λ_w = -1419878944274035 / 2^49`. -/
def solveEigenKernel : RowKernel :=
  eigenRowKernel 2008 EigenResidual.trigTableLiteral2008 (-1419878944274035) 49

/-- The record of the stored trial at the mesh 2008 and the number `1069311637092758433 / 2^62`,
the mass weight `23187/100000` rounded down to the grid `2^-62`. -/
def solveTrialKernel : RowKernel :=
  auxiliaryRowKernel 2008 EigenResidual.trigTableLiteral2008 1069311637092758433 62

/-- The word `i < 4` of the node `a` in the list `ws` of the 128 words of its block of 32
nodes: the entry `4 (a mod 32) + i`. -/
def periodWord (ws : List ℕ) (a i : ℕ) : ℕ := List.getD ws (Nat.add (Nat.mul 4 (a % 32)) i) 0

/-- The integer that the word `i` of the node `a` stands for: the word times `2^480`. -/
def periodBound (ws : List ℕ) (a i : ℕ) : ℤ := Int.ofNat (Nat.shiftLeft (periodWord ws a i) 480)

/-- The integer of the stored upper end of the weight of the node `a`, over
`EigenResidual.eigenWeightDen`. -/
def periodWeight (a : ℕ) : ℤ := pairValue (EigenResidual.eigenWeightUpperIntPair a)

/-- **The test of the node `a` of the mesh 2008** with the list `ws` of the words of its block:
`periodNodeCheck` at the two records, the moment record of the window `2002`, the window
`1001`, the caps and the guard width of the module docstring, the integer of the weight and
the four stored bounds of the node. -/
def periodNodeOk (ws : List ℕ) (a : ℕ) : Bool :=
  periodNodeCheck solveEigenKernel solveTrialKernel November.opKernel 1001 96 (Nat.pow 2 92)
    (Nat.pow 2 240) (Nat.pow 2 231) (Nat.pow 2 230) (Nat.pow 2 231) (periodWeight a)
    (periodBound ws a 0) (periodBound ws a 1) (periodBound ws a 2) (periodBound ws a 3) a

end NavierStokes.Nonuniqueness.Exact.AuxSolve
