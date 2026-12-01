/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Programs
public import NavierStokes.Nonuniqueness.Exact.OddBall.NodeWordPrograms
public import NavierStokes.Nonuniqueness.Exact.AuxSolve.PeriodNodeCheck

/-!
# The programs of a node of the ball family of the residual of the solve

## Motivation

The residual of the solve of the trial of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
pp. 39 and 43) needs the 25 pairings over the ball of radius `32` of the table part `T⁰` of
the residual with the fields `Q ψ̄_j` of the odd sector. The node kernel of the ball family of
the odd residual columns (`OddBall.blockOut`) pairs 30 fields at a node `r = 32 u / v`: 25
columns `T_a + Q ψ̄_a`, whose tables it reads from stored rows, and five fields `Q ψ̄_i`. Which
stored rows make it compute the pairings of `T⁰`, and which checks does the kernel run at one
node?

## The idea

Take the block `0` of that kernel with the table of `T⁰` at the column `0` and the zero table
at the columns `1` to `24`. Its 30 fields are then `T⁰ + Q ψ̄_0`, `Q ψ̄_1`, …, `Q ψ̄_24` and
`Q ψ̄_0`, …, `Q ψ̄_4`, so the pair `(0, k)` less the pair `(k, 25)` is the pairing of `T⁰` with
`Q ψ̄_k`, and the pair `(0, 25)` less the pair `(25, 25)` is the pairing with `Q ψ̄_0`.

The rows of the table come from the row program of the residual of the solve. At a node with
the words `lit`, the record of the stored eigenfunction gives the adjoint rows and the record
of the stored trial the Stokes rows, both on the scale `22² · 2^222`, and their sum is the row
of the table of `T⁰`. The table program of the columns (`OddBall.rowTable`) takes a row on the
scale `484 · 2^283`, so the sum is multiplied by `2^61`, exactly. The scale `s` of the kernel
enters as for the columns: the weight of the node is shifted by `s` bits.

The kernel reads the table of the column `a` from the slots `3 (a mod 5)`, `3 (a mod 5) + 1`,
`3 (a mod 5) + 2`, of width `128 · 799`, of the stored rows of the group `a / 5`, and it
subtracts the bias of a row from each slot. So a zero table is not the number `0`: its three
slots hold the bias. The stored rows of the group `0` are the three rows of the table of `T⁰`
followed by twelve zero rows, and the stored rows of the groups `1` to `4` are fifteen zero
rows, all in the biased form.

This module has the definitions that a certificate module evaluates, and nothing else.

## Main results

Definitions only (one example, the November data; all words `lit`, all nodes `u / v`, all
scales `s`, all caps).

* `ballEigenKernel lit`, `ballTrialKernel lit`: the records of the stored eigenfunction at
  `λ_w` and of the stored trial at the mass weight, at a node with the words `lit`.
* `solveTableRow lit k`, `solveTable lit u v s`: the rows of the table of `T⁰` on the scale
  `484 · 2^283`, and its table for the kernel.
* `groupOfRows row`: fifteen rows side by side in the biased form; `solveGroupRow`,
  `solveGroup lit u v s`: the stored rows of the group `0`; `zeroGroup`: fifteen zero rows.
* `solveTabs tab`: the stored rows of the five groups; `solveBlockOut u v s tab`: the output of
  the block `0`.
* `solveRowsCheck`, `solveOutputCheck`: the two checks of a node.
* `solveNodeGroup`, `solveNodeOut`, `solveNodeRowsCheck`, `solveNodeOutputCheck`: the same at
  the node `i` of the panel `p` of a rule with `P` panels, with the words that the kernel
  computes.

## Relations

`OddBall.rowTable`, `rowSumsOk`, `tableWeight` (`Exact/OddBall/TableRowPrograms.lean`),
`OddBall.storedTable`, `blockOut`, `entryRowsOk`, `groupTables` (`ExactCert/OddBall/Programs.lean`),
`OddBall.ballWords` (`Exact/OddBall/NodeWordPrograms.lean`); `OddPrograms.eigenRowKernel`,
`auxiliaryRowKernel` (`ExactCert/OddPrograms/Records.lean`); `RowKernel.adjointRow`, `stokesRow`,
`solveLeafCheck`, `derivGuards` (`Exact/AuxSolve/SolvePrograms.lean`); `sumRow`, `rowCaps`
(`Exact/AuxSolve/PeriodNodeCheck.lean`). `OddBall.groupTables` is `groupOfRows` at the rows of
five columns; an `example` proves it. `solveEigenKernel`, `solveTrialKernel`
(`ExactCert/AuxSolve/PeriodCheck.lean`) are the same two records at the mesh `2008`. The
statements about these programs are in `ExactCert/AuxSolve/BallBlock.lean`.

## What stays open

Nothing here: a definition proves nothing. The scale of a panel, the number of panels and the
caps of a node are arguments; no value of them is fixed here, and no node is checked.
-/

@[expose] public section

open CAS.Numerics
open NavierStokes.Nonuniqueness.Ball (TableRows gramNodeU gramNodeV)
open NavierStokes.Nonuniqueness.Exact.OddPrograms
open NavierStokes.Nonuniqueness.Exact.OddBall

namespace NavierStokes.Nonuniqueness.Exact.AuxSolve

/-! ### The rows and the table of the column `0` -/

/-- The record of the stored eigenfunction at a node of the ball with the words `lit`, at the
multiplier of the trial, `λ_w = -1419878944274035 / 2^49`: the mesh `351` and the node index
`1`, so that the word of the frequency `k < 1404` is read at the place `k`. -/
def ballEigenKernel (lit : ℕ) : RowKernel := eigenRowKernel 351 lit (-1419878944274035) 49

/-- The record of the stored trial at a node of the ball with the words `lit`, at the number
`1069311637092758433 / 2^62`, the mass weight `23187/100000` rounded down to the grid `2^-62`. -/
def ballTrialKernel (lit : ℕ) : RowKernel :=
  auxiliaryRowKernel 351 lit 1069311637092758433 62

/-- **The row of the component `k` of the table of `T⁰` on the scale `484 · 2^283`**, at the
node with the words `lit`: `2^61` times the sum of the adjoint row of the eigenfunction and
the Stokes row of the trial, which are on the scale `22² · 2^222`. The factor is exact; it
gives the scale that `OddBall.scaledRow` takes. -/
def solveTableRow (lit k : ℕ) : ℤ :=
  Int.mul (Int.ofNat (Nat.pow 2 61)) (sumRow (ballEigenKernel lit) (ballTrialKernel lit) 1 k)

/-- **The table of `T⁰` for the node kernel** at the node `r = 32 u / v` with the words `lit`,
divided by `2^s`: `OddBall.rowTable` at the rows `solveTableRow lit`, with the weight of the
node shifted by `s` bits. It holds minus the frame components of `2^-s T⁰`. -/
def solveTable (lit u v s : ℕ) : TableRows :=
  rowTable (Nat.shiftRight (tableWeight u v) s) (solveTableRow lit)

/-! ### The stored rows of the five groups -/

/-- **Fifteen packed rows side by side, in the biased form**: the row `row t k` of the
component `k < 3` of the column `t < 5` of a group, plus the bias of `799` slots of width
`128`, in the slot `3 t + k` of width `128 · 799`. This is the layout that `OddBall.storedTable`
reads. -/
def groupOfRows (row : ℕ → ℕ → ℤ) : ℕ :=
  natSum 15 fun m ↦ Nat.shiftLeft
    (Int.toNat (Int.add (row (m / 3) (m % 3)) (zBias 128 799)))
    (Nat.mul (Nat.mul 128 799) m)

/-- The row of the component `k` of the column `t` of the group `0` of the block of the solve:
the row of the table of `T⁰` for `t = 0` (the cosine row for `k = 0`, the sine rows for
`k = 1, 2`), and the zero row for the columns `1` to `4`. -/
def solveGroupRow (lit u v s t k : ℕ) : ℤ :=
  cond (Nat.beq t 0)
    (cond (Nat.beq k 0) (solveTable lit u v s).r0c
      (cond (Nat.beq k 1) (solveTable lit u v s).r1s (solveTable lit u v s).r2s))
    0

/-- **The stored rows of the group `0` of the block of the solve** at the node `r = 32 u / v`
with the words `lit` and the scale `s`: the three rows of the table of `T⁰` in the slots `0`,
`1`, `2`, and zero rows in the slots `3` to `14`. -/
def solveGroup (lit u v s : ℕ) : ℕ := groupOfRows (solveGroupRow lit u v s)

/-- **The stored rows of a group of five zero tables**: fifteen zero rows side by side. Every
slot holds the bias of a row, because the kernel subtracts it. -/
def zeroGroup : ℕ := groupOfRows fun _ _ ↦ 0

/-- **The stored rows of the five groups of the block of the solve**, for the stored rows
`tab` of the group `0`: `tab` for the group `0` and `zeroGroup` for the others. -/
def solveTabs (tab g : ℕ) : ℕ := cond (Nat.beq g 0) tab zeroGroup

/-- **The output of the block of the solve at the node `r = 32 u / v`**, for the scale `s` and
the stored rows `tab` of the group `0`: the block `0` of `OddBall.blockOut` on the stored rows
`solveTabs tab`. Its 30 fields are `T⁰ + Q ψ̄_0`, then `Q ψ̄_1`, …, `Q ψ̄_24`, then `Q ψ̄_0`, …,
`Q ψ̄_4`, all divided by `2^s`; the output has 930 slots and the flag. -/
def solveBlockOut (u v s tab : ℕ) : ℕ := blockOut u v s (solveTabs tab) 0

/-! ### The checks of a node -/

/-- **The check of the rows of the column `0` at a node**, for the words `lit`, the node
`r = 32 u / v` and the scale `s`: the checks of the leaves with the caps `capD`, `capM` and the
guards of the derivative stages at the width `gD` of the two records; the caps `capA`, `capB`
of the adjoint rows and of the Stokes rows; the sums of the three table rows (every kept half
at most `capH`, every dropped tail at most `capT`, in units of `2 ^ (-48)`); and the fifteen
rows of the group `0` side by side are the number `tab`. -/
def solveRowsCheck (lit u v s gD capD capM capA capB capH capT tab : ℕ) : Bool :=
  (ballEigenKernel lit).solveLeafCheck capD capM 1 && (ballEigenKernel lit).derivGuards gD 1 &&
    (ballTrialKernel lit).solveLeafCheck capD capM 1 && (ballTrialKernel lit).derivGuards gD 1 &&
    rowCaps (ballEigenKernel lit) ((ballEigenKernel lit).adjointRow 1 0) capA &&
    rowCaps (ballTrialKernel lit) ((ballTrialKernel lit).stokesRow 1 0) capB &&
    rowSumsOk (Nat.shiftRight (tableWeight u v) s) (solveTableRow lit) capH capT &&
    Nat.beq (solveGroup lit u v s) tab

/-- **The check of the output of the block of the solve at a node**: the output on the stored
rows `tab` is the number `out`, the slots of the unscaled entry rows fit `56` bits, and the
flag of the output, its slot `930`, is `1`. -/
def solveOutputCheck (u v s tab out : ℕ) : Bool :=
  Nat.beq (solveBlockOut u v s tab) out && entryRowsOk u v && Nat.beq (slot 128 930 out) 1

/-! ### The node `i` of the panel `p` of a rule with `P` panels -/

/-- The stored rows of the group `0` at the node `i` of the panel `p` of the rule with `P`
panels, at the scale `s`, as a program of the node: the words are those that the kernel
computes. -/
def solveNodeGroup (P s p i : ℕ) : ℕ :=
  solveGroup (ballWords (gramNodeU p i) (gramNodeV P i)) (gramNodeU p i) (gramNodeV P i) s

/-- **The output of the block of the solve at the node `i` of the panel `p`** of the rule with
`P` panels, at the scale `s`, as a program of the node: the kernel on the computed rows. -/
def solveNodeOut (P s p i : ℕ) : ℕ :=
  solveBlockOut (gramNodeU p i) (gramNodeV P i) s (solveNodeGroup P s p i)

/-- The check of the rows at the node `i` of the panel `p` of the rule with `P` panels against
the literal `tab`, at the scale `s` and the caps of `solveRowsCheck`. -/
def solveNodeRowsCheck (P s gD capD capM capA capB capH capT p i tab : ℕ) : Bool :=
  solveRowsCheck (ballWords (gramNodeU p i) (gramNodeV P i)) (gramNodeU p i) (gramNodeV P i) s
    gD capD capM capA capB capH capT tab

/-- The check of the output at the node `i` of the panel `p` of the rule with `P` panels
against the literal `out`, on the stored rows `tab`, at the scale `s`. -/
def solveNodeOutputCheck (P s p i tab out : ℕ) : Bool :=
  solveOutputCheck (gramNodeU p i) (gramNodeV P i) s tab out

/-! ### The layout is that of the columns -/

/-- `OddBall.groupTables`, the fifteen table rows of five residual columns side by side, is
`groupOfRows` at the rows of the columns: both are the same program. -/
example (lit u v s g : ℕ) :
    groupTables lit u v s g = groupOfRows (groupRow lit u v s g) :=
  rfl

end NavierStokes.Nonuniqueness.Exact.AuxSolve
