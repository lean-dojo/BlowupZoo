/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes140
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes141
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes142
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes143
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 35 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `35` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut35`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks35`: `SolveBallNodeChecks 35 i (solveBallPanelOut35 i)` for `i < 32`.
  `solveBallOut_panel35`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum35`, `solveBallPanelSumInt35`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum35`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 35` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `1120 ≤ n ≤ 1151`, of the node modules
`BallNodes140.lean` to `BallNodes143.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `35`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut35 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut1120, solveBallNodeOut1121, solveBallNodeOut1122, solveBallNodeOut1123,
    solveBallNodeOut1124, solveBallNodeOut1125, solveBallNodeOut1126, solveBallNodeOut1127,
    solveBallNodeOut1128, solveBallNodeOut1129, solveBallNodeOut1130, solveBallNodeOut1131,
    solveBallNodeOut1132, solveBallNodeOut1133, solveBallNodeOut1134, solveBallNodeOut1135,
    solveBallNodeOut1136, solveBallNodeOut1137, solveBallNodeOut1138, solveBallNodeOut1139,
    solveBallNodeOut1140, solveBallNodeOut1141, solveBallNodeOut1142, solveBallNodeOut1143,
    solveBallNodeOut1144, solveBallNodeOut1145, solveBallNodeOut1146, solveBallNodeOut1147,
    solveBallNodeOut1148, solveBallNodeOut1149, solveBallNodeOut1150, solveBallNodeOut1151] i 0

/-- **Every node of the panel `35` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks35 :
    ∀ i < 32, SolveBallNodeChecks 35 i (solveBallPanelOut35 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1120 solveBallOutputCheck_node1120,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1121 solveBallOutputCheck_node1121,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1122 solveBallOutputCheck_node1122,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1123 solveBallOutputCheck_node1123,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1124 solveBallOutputCheck_node1124,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1125 solveBallOutputCheck_node1125,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1126 solveBallOutputCheck_node1126,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1127 solveBallOutputCheck_node1127,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1128 solveBallOutputCheck_node1128,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1129 solveBallOutputCheck_node1129,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1130 solveBallOutputCheck_node1130,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1131 solveBallOutputCheck_node1131,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1132 solveBallOutputCheck_node1132,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1133 solveBallOutputCheck_node1133,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1134 solveBallOutputCheck_node1134,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1135 solveBallOutputCheck_node1135,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1136 solveBallOutputCheck_node1136,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1137 solveBallOutputCheck_node1137,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1138 solveBallOutputCheck_node1138,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1139 solveBallOutputCheck_node1139,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1140 solveBallOutputCheck_node1140,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1141 solveBallOutputCheck_node1141,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1142 solveBallOutputCheck_node1142,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1143 solveBallOutputCheck_node1143,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1144 solveBallOutputCheck_node1144,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1145 solveBallOutputCheck_node1145,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1146 solveBallOutputCheck_node1146,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1147 solveBallOutputCheck_node1147,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1148 solveBallOutputCheck_node1148,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1149 solveBallOutputCheck_node1149,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1150 solveBallOutputCheck_node1150,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1151 solveBallOutputCheck_node1151]

/-- The outputs of the block of the solve at the `32` nodes of the panel `35`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel35 : ∀ i < 32, solveBallOut 35 i = solveBallPanelOut35 i :=
  fun i hi ↦ (solveBallPanelChecks35 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `35`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum35 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 35 solveBallPanelOut35)

/-- The literal of the panel `35` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt35 : (solveBallPanelSum35 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 35 solveBallPanelOut35 := by
  cega

/-- **The sum of the rule on the panel `35`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 35` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum35 : (solveBallPanelSum35 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 35 + zBias 256 930 :=
  solveBallPanelSumInt35.trans
    (panelPairSumInt_eq solvePanelScale 64 930 35 solveBallOut_panel35)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
