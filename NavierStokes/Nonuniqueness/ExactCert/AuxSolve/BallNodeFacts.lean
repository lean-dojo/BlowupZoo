/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import NavierStokes.Nonuniqueness.Exact.BallRule.PanelSumPrograms

/-!
# The ball family of the residual of the solve: a checked node, the scales and the weights

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs
the pairings over the ball of radius `32` of the table part `T⁰` of the residual with the
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels. A node module proves two closed
statements about literals: the check of the stored rows and the check of the stored output on
these rows. The rule sums the outputs of all nodes with integer weights. What do the two
checks give for the output as a program of the node, with which factor does a panel count, and
do the weights fit the slots of a total?

## The idea

A passed check of the rows says that the stored rows are the computed ones, `solveBallGroup p i`.
The passed check of the output then says that the stored output is `solveBallOut p i`, the
kernel on the computed rows, that its flag is `1` and that the entry rows fit. So both checks
hold with the programs of the node in the place of the two literals, and no literal is left in
what a node has proved.

The block of the solve of the panel `p` ran on fields divided by `2 ^ solveBallShift p`, so
its pair values are those of the fields over `4 ^ solveBallShift p`, and the integer weights of
the panel are multiplied by this number, `solvePanelScale p`. The weights of the rule add up
to `32³ / 3` on the grid `2⁻⁶⁴`, and with the scales of the first ten panels the sum is below
`14968 · 2 ^ 64`: one sum of `2048` natural numbers that the kernel evaluates. As
`14968 ≤ 2 ^ 63`, the weighted sums of the pair slots fit the slots of `256` bits of a total.

## Main results

All for one example, the November data on the rule with `64` panels; every node `p`, `i` and
all literals.

* `solvePanelScale p` (a definition that the kernel evaluates), `solvePanelScale_eq`: the scale
  `4 ^ solveBallShift p` of the panel `p`.
* `solveBallGroup_eq_of_rowsCheck`, `solveBallOut_eq_of_checks`, `slot_solveBallOut_of_checks`,
  `entryRowsOk_of_solveBallOutputCheck`: stored rows and a stored output that pass the two
  checks are the computed ones, the flag of the output is `1`, the entry rows fit `56` bits.
* `SolveBallNodeChecks p i out`, `solveBallNodeChecks_of_checks`: the facts of a checked node in
  one proposition, from the two theorems of a node module; its fields `rows` and `output` are
  the two checks at the computed rows and the computed output.
* `scaledWeightSumOk_solvePanelScale`, `sum_scaledNodeWeight_solvePanelScale_le`: the scaled
  integer weights of the `2048` nodes add up to at most `14968 · 2 ^ 64`.

## Relations

`solveBallShift`, `solveBallGroup`, `solveBallRowsCheck`, `solveBallOutputCheck`, `solveBallOut`
(`ExactCert/AuxSolve/BallNodeCheck.lean`) and the programs behind them
(`ExactCert/AuxSolve/BallBlockPrograms.lean`); `OddBall.entryRowsOk`
(`ExactCert/OddBall/Programs.lean`); `BallRule.scaledNodeWeight`
(`Exact/BallRule/PanelRulePrograms.lean`), `BallRule.scaledWeightSumOk`,
`sum_scaledNodeWeight_le_of_scaledWeightSumOk` (`Exact/BallRule/PanelSumPrograms.lean`). The
modules `BallPanel<p>.lean` and `BallTotals.lean`, which
`Computation/Exact/generate-solve-ball.py` writes, use every statement here; the bound of the
weights is the hypothesis `hS` of `BallRule.totalSlot_eq_panelSlotSum_of_panelTotal`. The twins
for the ball family of the odd residual columns are `OddBall.NodeChecks`, `nodeChecks_of_five`
(`ExactCert/OddBall/NodeFacts.lean`), `OddBall.panelScale` and `OddBall.sum_scaledNodeWeight_le`
(`ExactCert/OddBall/PanelSums.lean`, `TotalSums.lean`); that family has five groups of rows and
five blocks at a node, this one has one of each.

## What stays open

No node is checked here: the two checks are hypotheses, and the node modules prove them. What
the two checks say about the pairings of `T⁰` at a node is not stated here.
-/

@[expose] public section

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball (gramNodeU gramNodeV)
open NavierStokes.Nonuniqueness.Exact.OddBall (entryRowsOk)
open NavierStokes.Nonuniqueness.Exact.BallRule

namespace NavierStokes.Nonuniqueness.Exact.AuxSolve

/-! ### The scale of a panel -/

/-- **The scale of the pair values in the panel `p`**: `4 ^ solveBallShift p`. The block of the
solve of the panel ran on fields divided by `2 ^ solveBallShift p`, so the pair values of its
outputs are those of the fields over this number, and the integer weights of the panel are
multiplied by it. It is `4 ^ 8` in the first panel and `1` from the panel `10` on. -/
def solvePanelScale (p : ℕ) : ℕ := Nat.pow 4 (solveBallShift p)

/-- The scale of the panel `p` is `4 ^ solveBallShift p`. By definition. -/
theorem solvePanelScale_eq (p : ℕ) : solvePanelScale p = 4 ^ solveBallShift p :=
  rfl

/-! ### What the two checks of a node give -/

/-- **Stored rows that pass the check of the rows of a node are the computed ones.** If the
literal `tab` passes `solveBallRowsCheck` at the node `i` of the panel `p`, then `tab` is
`solveBallGroup p i`, the fifteen rows of the group `0` as the row programs compute them. -/
theorem solveBallGroup_eq_of_rowsCheck {p i tab : ℕ} (h₁ : solveBallRowsCheck p i tab = true) :
    solveBallGroup p i = tab := by
  unfold solveBallRowsCheck solveNodeRowsCheck solveRowsCheck at h₁
  unfold solveBallGroup solveNodeGroup
  exact Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp h₁).2

/-- **A stored output that passes the two checks of a node is the computed one.** If the
stored rows `tab` pass the check of the rows of the node `i` of the panel `p` and the literal
`out` passes the check of the output on them, then `out` is `solveBallOut p i`, the output of
the block of the solve as a program of the node. -/
theorem solveBallOut_eq_of_checks {p i tab out : ℕ} (h₁ : solveBallRowsCheck p i tab = true)
    (h₂ : solveBallOutputCheck p i tab out = true) : solveBallOut p i = out := by
  have hg := solveBallGroup_eq_of_rowsCheck h₁
  unfold solveBallGroup solveNodeGroup at hg
  unfold solveBallOutputCheck solveNodeOutputCheck solveOutputCheck at h₂
  unfold solveBallOut solveNodeOut solveNodeGroup
  rw [hg]
  exact Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h₂).1).1

/-- **The flag of a node that passes its two checks is `1`**: under the hypotheses of
`solveBallOut_eq_of_checks`, the slot `930` of `solveBallOut p i` is `1`, so every guard of the
node kernel passes. -/
theorem slot_solveBallOut_of_checks {p i tab out : ℕ}
    (h₁ : solveBallRowsCheck p i tab = true) (h₂ : solveBallOutputCheck p i tab out = true) :
    slot 128 930 (solveBallOut p i) = 1 := by
  rw [solveBallOut_eq_of_checks h₁ h₂]
  unfold solveBallOutputCheck solveNodeOutputCheck solveOutputCheck at h₂
  exact Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp h₂).2

/-- A passed check of the output of a node of the family gives that the unscaled entry rows of
the node fit `56` bits, whatever the stored rows and the literal. -/
theorem entryRowsOk_of_solveBallOutputCheck {p i tab out : ℕ}
    (h₂ : solveBallOutputCheck p i tab out = true) :
    entryRowsOk (gramNodeU p i) (gramNodeV 64 i) = true := by
  unfold solveBallOutputCheck solveNodeOutputCheck solveOutputCheck at h₂
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h₂).1).2

/-! ### What a node module gives -/

/-- **A node of the family that passed its two checks, with its stored output `out`.** The
output of the node is `out`, its flag is `1`, the unscaled entry rows fit `56` bits, and the
two checks hold with the computed rows `solveBallGroup p i` and the computed output
`solveBallOut p i` in the place of the literals. -/
structure SolveBallNodeChecks (p i out : ℕ) : Prop where
  /-- The output of the node is the stored literal. -/
  out_eq : solveBallOut p i = out
  /-- The flag of the output of the node, its slot `930`, is `1`. -/
  flag : slot 128 930 (solveBallOut p i) = 1
  /-- The unscaled entry rows of the node fit `56` bits. -/
  entry : entryRowsOk (gramNodeU p i) (gramNodeV 64 i) = true
  /-- The computed rows of the group `0` pass the check of the rows. -/
  rows : solveBallRowsCheck p i (solveBallGroup p i) = true
  /-- The computed output passes the check of the output on the computed rows. -/
  output : solveBallOutputCheck p i (solveBallGroup p i) (solveBallOut p i) = true

/-- **The two theorems of a node module give `SolveBallNodeChecks`**: the check of the rows
against the literal `tab` and the check of the output on `tab` against the literal `out`. -/
theorem solveBallNodeChecks_of_checks {p i tab out : ℕ}
    (h₁ : solveBallRowsCheck p i tab = true) (h₂ : solveBallOutputCheck p i tab out = true) :
    SolveBallNodeChecks p i out where
  out_eq := solveBallOut_eq_of_checks h₁ h₂
  flag := slot_solveBallOut_of_checks h₁ h₂
  entry := entryRowsOk_of_solveBallOutputCheck h₂
  rows := by
    rw [solveBallGroup_eq_of_rowsCheck h₁]
    exact h₁
  output := by
    rw [solveBallGroup_eq_of_rowsCheck h₁, solveBallOut_eq_of_checks h₁ h₂]
    exact h₂

/-! ### The sum of the scaled weights -/

/-- The scaled integer weights of the `2048` nodes of the family pass the test
`scaledWeightSumOk` with `S = 14968`: one sum that the kernel evaluates. -/
theorem scaledWeightSumOk_solvePanelScale :
    scaledWeightSumOk solvePanelScale 64 14968 = true := by
  cega

/-- **The scaled integer weights of the `2048` nodes add up to at most `14968 · 2 ^ 64`.** The
weights of the rule with `64` panels add up to `32³ / 3` on the grid `2⁻⁶⁴`, and those of the
panels `0` to `9` count with the scales `4 ^ 8`, `4 ^ 4`, `4 ^ 4`, `4 ^ 4`, `4 ^ 3`, `4 ^ 3`,
`4 ^ 2`, `4 ^ 2`, `4`, `4`. As `14968 ≤ 2 ^ 63`, this is the hypothesis `hS` of
`BallRule.totalSlot_eq_panelSlotSum_of_panelTotal` for the totals of the family. -/
theorem sum_scaledNodeWeight_solvePanelScale_le :
    ∑ p ∈ range 64, ∑ i ∈ range 32, scaledNodeWeight solvePanelScale 64 p i ≤ 14968 * 2 ^ 64 :=
  sum_scaledNodeWeight_le_of_scaledWeightSumOk scaledWeightSumOk_solvePanelScale

end NavierStokes.Nonuniqueness.Exact.AuxSolve
