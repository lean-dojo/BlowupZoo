/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes60
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes61
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes62
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes63
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 15 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `15` pass its two checks, and which number is the sum of
the panel?

## The idea

The four node modules of the panel prove the two checks of each of its `32` nodes against
literals. The two theorems of a node give the proposition `SolveBallNodeChecks`: the output of
the node, as a program of the node, is the stored literal, its flag is `1`, and both checks
hold with the computed rows and the computed output. The `32` literals are collected in one
function of the node. Their `930` pair slots, widened to `256` bits and multiplied by the
scaled integer weights of the nodes, are added by the kernel's evaluator and stored with the
bias as a literal, which a second kernel run checks.

## Main results

One example each, the November data.

* `solveBallPanelOut15`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks15`: `SolveBallNodeChecks 15 i (solveBallPanelOut15 i)` for `i < 32`.
  `solveBallOut_panel15`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum15`, `solveBallPanelSumInt15`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum15`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 15` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `480 ≤ n ≤ 511`, of the node modules
`BallNodes60.lean` to `BallNodes63.lean`; `kernel_nat%` of
`Upstream/SymLean/Numerics/KernelLiteral.lean`.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-solve-ball.py`; do not edit.
-/

@[expose] public section

-- The kernel checks of this module run one after the other, so that the kernel releases the
-- numbers of one check before the next.
set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.AuxSolve

open CAS.Numerics
open NavierStokes.Nonuniqueness.Exact.BallRule (panelPairSum panelPairSumInt panelPairSumNat
  panelPairSumInt_eq)

/-- The stored outputs of the block of the solve at the node `i` of the panel `15`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut15 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut480, solveBallNodeOut481, solveBallNodeOut482, solveBallNodeOut483,
    solveBallNodeOut484, solveBallNodeOut485, solveBallNodeOut486, solveBallNodeOut487,
    solveBallNodeOut488, solveBallNodeOut489, solveBallNodeOut490, solveBallNodeOut491,
    solveBallNodeOut492, solveBallNodeOut493, solveBallNodeOut494, solveBallNodeOut495,
    solveBallNodeOut496, solveBallNodeOut497, solveBallNodeOut498, solveBallNodeOut499,
    solveBallNodeOut500, solveBallNodeOut501, solveBallNodeOut502, solveBallNodeOut503,
    solveBallNodeOut504, solveBallNodeOut505, solveBallNodeOut506, solveBallNodeOut507,
    solveBallNodeOut508, solveBallNodeOut509, solveBallNodeOut510, solveBallNodeOut511] i 0

/-- **Every node of the panel `15` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks15 :
    ∀ i < 32, SolveBallNodeChecks 15 i (solveBallPanelOut15 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node480 solveBallOutputCheck_node480,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node481 solveBallOutputCheck_node481,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node482 solveBallOutputCheck_node482,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node483 solveBallOutputCheck_node483,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node484 solveBallOutputCheck_node484,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node485 solveBallOutputCheck_node485,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node486 solveBallOutputCheck_node486,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node487 solveBallOutputCheck_node487,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node488 solveBallOutputCheck_node488,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node489 solveBallOutputCheck_node489,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node490 solveBallOutputCheck_node490,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node491 solveBallOutputCheck_node491,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node492 solveBallOutputCheck_node492,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node493 solveBallOutputCheck_node493,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node494 solveBallOutputCheck_node494,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node495 solveBallOutputCheck_node495,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node496 solveBallOutputCheck_node496,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node497 solveBallOutputCheck_node497,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node498 solveBallOutputCheck_node498,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node499 solveBallOutputCheck_node499,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node500 solveBallOutputCheck_node500,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node501 solveBallOutputCheck_node501,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node502 solveBallOutputCheck_node502,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node503 solveBallOutputCheck_node503,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node504 solveBallOutputCheck_node504,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node505 solveBallOutputCheck_node505,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node506 solveBallOutputCheck_node506,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node507 solveBallOutputCheck_node507,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node508 solveBallOutputCheck_node508,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node509 solveBallOutputCheck_node509,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node510 solveBallOutputCheck_node510,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node511 solveBallOutputCheck_node511]

/-- The outputs of the block of the solve at the `32` nodes of the panel `15`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel15 : ∀ i < 32, solveBallOut 15 i = solveBallPanelOut15 i :=
  fun i hi ↦ (solveBallPanelChecks15 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `15`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum15 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 15 solveBallPanelOut15)

/-- The literal of the panel `15` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt15 : (solveBallPanelSum15 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 15 solveBallPanelOut15 := by
  cega

/-- **The sum of the rule on the panel `15`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 15` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum15 : (solveBallPanelSum15 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 15 + zBias 256 930 :=
  solveBallPanelSumInt15.trans
    (panelPairSumInt_eq solvePanelScale 64 930 15 solveBallOut_panel15)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
