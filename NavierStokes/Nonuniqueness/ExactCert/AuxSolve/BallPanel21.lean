/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes84
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes85
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes86
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes87
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 21 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `21` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut21`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks21`: `SolveBallNodeChecks 21 i (solveBallPanelOut21 i)` for `i < 32`.
  `solveBallOut_panel21`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum21`, `solveBallPanelSumInt21`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum21`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 21` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `672 ≤ n ≤ 703`, of the node modules
`BallNodes84.lean` to `BallNodes87.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `21`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut21 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut672, solveBallNodeOut673, solveBallNodeOut674, solveBallNodeOut675,
    solveBallNodeOut676, solveBallNodeOut677, solveBallNodeOut678, solveBallNodeOut679,
    solveBallNodeOut680, solveBallNodeOut681, solveBallNodeOut682, solveBallNodeOut683,
    solveBallNodeOut684, solveBallNodeOut685, solveBallNodeOut686, solveBallNodeOut687,
    solveBallNodeOut688, solveBallNodeOut689, solveBallNodeOut690, solveBallNodeOut691,
    solveBallNodeOut692, solveBallNodeOut693, solveBallNodeOut694, solveBallNodeOut695,
    solveBallNodeOut696, solveBallNodeOut697, solveBallNodeOut698, solveBallNodeOut699,
    solveBallNodeOut700, solveBallNodeOut701, solveBallNodeOut702, solveBallNodeOut703] i 0

/-- **Every node of the panel `21` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks21 :
    ∀ i < 32, SolveBallNodeChecks 21 i (solveBallPanelOut21 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node672 solveBallOutputCheck_node672,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node673 solveBallOutputCheck_node673,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node674 solveBallOutputCheck_node674,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node675 solveBallOutputCheck_node675,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node676 solveBallOutputCheck_node676,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node677 solveBallOutputCheck_node677,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node678 solveBallOutputCheck_node678,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node679 solveBallOutputCheck_node679,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node680 solveBallOutputCheck_node680,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node681 solveBallOutputCheck_node681,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node682 solveBallOutputCheck_node682,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node683 solveBallOutputCheck_node683,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node684 solveBallOutputCheck_node684,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node685 solveBallOutputCheck_node685,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node686 solveBallOutputCheck_node686,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node687 solveBallOutputCheck_node687,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node688 solveBallOutputCheck_node688,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node689 solveBallOutputCheck_node689,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node690 solveBallOutputCheck_node690,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node691 solveBallOutputCheck_node691,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node692 solveBallOutputCheck_node692,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node693 solveBallOutputCheck_node693,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node694 solveBallOutputCheck_node694,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node695 solveBallOutputCheck_node695,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node696 solveBallOutputCheck_node696,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node697 solveBallOutputCheck_node697,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node698 solveBallOutputCheck_node698,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node699 solveBallOutputCheck_node699,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node700 solveBallOutputCheck_node700,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node701 solveBallOutputCheck_node701,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node702 solveBallOutputCheck_node702,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node703 solveBallOutputCheck_node703]

/-- The outputs of the block of the solve at the `32` nodes of the panel `21`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel21 : ∀ i < 32, solveBallOut 21 i = solveBallPanelOut21 i :=
  fun i hi ↦ (solveBallPanelChecks21 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `21`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum21 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 21 solveBallPanelOut21)

/-- The literal of the panel `21` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt21 : (solveBallPanelSum21 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 21 solveBallPanelOut21 := by
  cega

/-- **The sum of the rule on the panel `21`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 21` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum21 : (solveBallPanelSum21 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 21 + zBias 256 930 :=
  solveBallPanelSumInt21.trans
    (panelPairSumInt_eq solvePanelScale 64 930 21 solveBallOut_panel21)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
