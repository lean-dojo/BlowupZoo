/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes136
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes137
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes138
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes139
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 34 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `34` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut34`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks34`: `SolveBallNodeChecks 34 i (solveBallPanelOut34 i)` for `i < 32`.
  `solveBallOut_panel34`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum34`, `solveBallPanelSumInt34`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum34`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 34` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `1088 ≤ n ≤ 1119`, of the node modules
`BallNodes136.lean` to `BallNodes139.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `34`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut34 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut1088, solveBallNodeOut1089, solveBallNodeOut1090, solveBallNodeOut1091,
    solveBallNodeOut1092, solveBallNodeOut1093, solveBallNodeOut1094, solveBallNodeOut1095,
    solveBallNodeOut1096, solveBallNodeOut1097, solveBallNodeOut1098, solveBallNodeOut1099,
    solveBallNodeOut1100, solveBallNodeOut1101, solveBallNodeOut1102, solveBallNodeOut1103,
    solveBallNodeOut1104, solveBallNodeOut1105, solveBallNodeOut1106, solveBallNodeOut1107,
    solveBallNodeOut1108, solveBallNodeOut1109, solveBallNodeOut1110, solveBallNodeOut1111,
    solveBallNodeOut1112, solveBallNodeOut1113, solveBallNodeOut1114, solveBallNodeOut1115,
    solveBallNodeOut1116, solveBallNodeOut1117, solveBallNodeOut1118, solveBallNodeOut1119] i 0

/-- **Every node of the panel `34` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks34 :
    ∀ i < 32, SolveBallNodeChecks 34 i (solveBallPanelOut34 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1088 solveBallOutputCheck_node1088,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1089 solveBallOutputCheck_node1089,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1090 solveBallOutputCheck_node1090,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1091 solveBallOutputCheck_node1091,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1092 solveBallOutputCheck_node1092,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1093 solveBallOutputCheck_node1093,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1094 solveBallOutputCheck_node1094,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1095 solveBallOutputCheck_node1095,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1096 solveBallOutputCheck_node1096,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1097 solveBallOutputCheck_node1097,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1098 solveBallOutputCheck_node1098,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1099 solveBallOutputCheck_node1099,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1100 solveBallOutputCheck_node1100,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1101 solveBallOutputCheck_node1101,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1102 solveBallOutputCheck_node1102,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1103 solveBallOutputCheck_node1103,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1104 solveBallOutputCheck_node1104,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1105 solveBallOutputCheck_node1105,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1106 solveBallOutputCheck_node1106,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1107 solveBallOutputCheck_node1107,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1108 solveBallOutputCheck_node1108,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1109 solveBallOutputCheck_node1109,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1110 solveBallOutputCheck_node1110,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1111 solveBallOutputCheck_node1111,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1112 solveBallOutputCheck_node1112,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1113 solveBallOutputCheck_node1113,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1114 solveBallOutputCheck_node1114,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1115 solveBallOutputCheck_node1115,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1116 solveBallOutputCheck_node1116,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1117 solveBallOutputCheck_node1117,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1118 solveBallOutputCheck_node1118,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1119 solveBallOutputCheck_node1119]

/-- The outputs of the block of the solve at the `32` nodes of the panel `34`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel34 : ∀ i < 32, solveBallOut 34 i = solveBallPanelOut34 i :=
  fun i hi ↦ (solveBallPanelChecks34 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `34`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum34 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 34 solveBallPanelOut34)

/-- The literal of the panel `34` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt34 : (solveBallPanelSum34 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 34 solveBallPanelOut34 := by
  cega

/-- **The sum of the rule on the panel `34`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 34` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum34 : (solveBallPanelSum34 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 34 + zBias 256 930 :=
  solveBallPanelSumInt34.trans
    (panelPairSumInt_eq solvePanelScale 64 930 34 solveBallOut_panel34)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
