/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes80
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes81
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes82
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes83
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 20 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `20` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut20`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks20`: `SolveBallNodeChecks 20 i (solveBallPanelOut20 i)` for `i < 32`.
  `solveBallOut_panel20`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum20`, `solveBallPanelSumInt20`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum20`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 20` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `640 ≤ n ≤ 671`, of the node modules
`BallNodes80.lean` to `BallNodes83.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `20`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut20 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut640, solveBallNodeOut641, solveBallNodeOut642, solveBallNodeOut643,
    solveBallNodeOut644, solveBallNodeOut645, solveBallNodeOut646, solveBallNodeOut647,
    solveBallNodeOut648, solveBallNodeOut649, solveBallNodeOut650, solveBallNodeOut651,
    solveBallNodeOut652, solveBallNodeOut653, solveBallNodeOut654, solveBallNodeOut655,
    solveBallNodeOut656, solveBallNodeOut657, solveBallNodeOut658, solveBallNodeOut659,
    solveBallNodeOut660, solveBallNodeOut661, solveBallNodeOut662, solveBallNodeOut663,
    solveBallNodeOut664, solveBallNodeOut665, solveBallNodeOut666, solveBallNodeOut667,
    solveBallNodeOut668, solveBallNodeOut669, solveBallNodeOut670, solveBallNodeOut671] i 0

/-- **Every node of the panel `20` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks20 :
    ∀ i < 32, SolveBallNodeChecks 20 i (solveBallPanelOut20 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node640 solveBallOutputCheck_node640,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node641 solveBallOutputCheck_node641,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node642 solveBallOutputCheck_node642,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node643 solveBallOutputCheck_node643,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node644 solveBallOutputCheck_node644,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node645 solveBallOutputCheck_node645,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node646 solveBallOutputCheck_node646,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node647 solveBallOutputCheck_node647,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node648 solveBallOutputCheck_node648,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node649 solveBallOutputCheck_node649,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node650 solveBallOutputCheck_node650,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node651 solveBallOutputCheck_node651,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node652 solveBallOutputCheck_node652,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node653 solveBallOutputCheck_node653,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node654 solveBallOutputCheck_node654,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node655 solveBallOutputCheck_node655,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node656 solveBallOutputCheck_node656,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node657 solveBallOutputCheck_node657,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node658 solveBallOutputCheck_node658,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node659 solveBallOutputCheck_node659,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node660 solveBallOutputCheck_node660,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node661 solveBallOutputCheck_node661,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node662 solveBallOutputCheck_node662,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node663 solveBallOutputCheck_node663,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node664 solveBallOutputCheck_node664,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node665 solveBallOutputCheck_node665,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node666 solveBallOutputCheck_node666,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node667 solveBallOutputCheck_node667,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node668 solveBallOutputCheck_node668,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node669 solveBallOutputCheck_node669,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node670 solveBallOutputCheck_node670,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node671 solveBallOutputCheck_node671]

/-- The outputs of the block of the solve at the `32` nodes of the panel `20`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel20 : ∀ i < 32, solveBallOut 20 i = solveBallPanelOut20 i :=
  fun i hi ↦ (solveBallPanelChecks20 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `20`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum20 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 20 solveBallPanelOut20)

/-- The literal of the panel `20` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt20 : (solveBallPanelSum20 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 20 solveBallPanelOut20 := by
  cega

/-- **The sum of the rule on the panel `20`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 20` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum20 : (solveBallPanelSum20 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 20 + zBias 256 930 :=
  solveBallPanelSumInt20.trans
    (panelPairSumInt_eq solvePanelScale 64 930 20 solveBallOut_panel20)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
