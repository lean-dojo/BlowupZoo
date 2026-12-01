/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes64
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes65
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes66
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes67
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 16 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `16` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut16`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks16`: `SolveBallNodeChecks 16 i (solveBallPanelOut16 i)` for `i < 32`.
  `solveBallOut_panel16`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum16`, `solveBallPanelSumInt16`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum16`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 16` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `512 ≤ n ≤ 543`, of the node modules
`BallNodes64.lean` to `BallNodes67.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `16`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut16 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut512, solveBallNodeOut513, solveBallNodeOut514, solveBallNodeOut515,
    solveBallNodeOut516, solveBallNodeOut517, solveBallNodeOut518, solveBallNodeOut519,
    solveBallNodeOut520, solveBallNodeOut521, solveBallNodeOut522, solveBallNodeOut523,
    solveBallNodeOut524, solveBallNodeOut525, solveBallNodeOut526, solveBallNodeOut527,
    solveBallNodeOut528, solveBallNodeOut529, solveBallNodeOut530, solveBallNodeOut531,
    solveBallNodeOut532, solveBallNodeOut533, solveBallNodeOut534, solveBallNodeOut535,
    solveBallNodeOut536, solveBallNodeOut537, solveBallNodeOut538, solveBallNodeOut539,
    solveBallNodeOut540, solveBallNodeOut541, solveBallNodeOut542, solveBallNodeOut543] i 0

/-- **Every node of the panel `16` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks16 :
    ∀ i < 32, SolveBallNodeChecks 16 i (solveBallPanelOut16 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node512 solveBallOutputCheck_node512,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node513 solveBallOutputCheck_node513,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node514 solveBallOutputCheck_node514,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node515 solveBallOutputCheck_node515,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node516 solveBallOutputCheck_node516,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node517 solveBallOutputCheck_node517,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node518 solveBallOutputCheck_node518,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node519 solveBallOutputCheck_node519,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node520 solveBallOutputCheck_node520,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node521 solveBallOutputCheck_node521,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node522 solveBallOutputCheck_node522,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node523 solveBallOutputCheck_node523,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node524 solveBallOutputCheck_node524,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node525 solveBallOutputCheck_node525,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node526 solveBallOutputCheck_node526,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node527 solveBallOutputCheck_node527,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node528 solveBallOutputCheck_node528,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node529 solveBallOutputCheck_node529,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node530 solveBallOutputCheck_node530,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node531 solveBallOutputCheck_node531,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node532 solveBallOutputCheck_node532,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node533 solveBallOutputCheck_node533,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node534 solveBallOutputCheck_node534,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node535 solveBallOutputCheck_node535,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node536 solveBallOutputCheck_node536,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node537 solveBallOutputCheck_node537,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node538 solveBallOutputCheck_node538,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node539 solveBallOutputCheck_node539,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node540 solveBallOutputCheck_node540,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node541 solveBallOutputCheck_node541,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node542 solveBallOutputCheck_node542,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node543 solveBallOutputCheck_node543]

/-- The outputs of the block of the solve at the `32` nodes of the panel `16`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel16 : ∀ i < 32, solveBallOut 16 i = solveBallPanelOut16 i :=
  fun i hi ↦ (solveBallPanelChecks16 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `16`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum16 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 16 solveBallPanelOut16)

/-- The literal of the panel `16` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt16 : (solveBallPanelSum16 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 16 solveBallPanelOut16 := by
  cega

/-- **The sum of the rule on the panel `16`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 16` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum16 : (solveBallPanelSum16 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 16 + zBias 256 930 :=
  solveBallPanelSumInt16.trans
    (panelPairSumInt_eq solvePanelScale 64 930 16 solveBallOut_panel16)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
