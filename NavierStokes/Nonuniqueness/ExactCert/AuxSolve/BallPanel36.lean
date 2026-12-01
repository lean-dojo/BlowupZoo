/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes144
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes145
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes146
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes147
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 36 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `36` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut36`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks36`: `SolveBallNodeChecks 36 i (solveBallPanelOut36 i)` for `i < 32`.
  `solveBallOut_panel36`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum36`, `solveBallPanelSumInt36`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum36`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 36` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `1152 ≤ n ≤ 1183`, of the node modules
`BallNodes144.lean` to `BallNodes147.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `36`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut36 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut1152, solveBallNodeOut1153, solveBallNodeOut1154, solveBallNodeOut1155,
    solveBallNodeOut1156, solveBallNodeOut1157, solveBallNodeOut1158, solveBallNodeOut1159,
    solveBallNodeOut1160, solveBallNodeOut1161, solveBallNodeOut1162, solveBallNodeOut1163,
    solveBallNodeOut1164, solveBallNodeOut1165, solveBallNodeOut1166, solveBallNodeOut1167,
    solveBallNodeOut1168, solveBallNodeOut1169, solveBallNodeOut1170, solveBallNodeOut1171,
    solveBallNodeOut1172, solveBallNodeOut1173, solveBallNodeOut1174, solveBallNodeOut1175,
    solveBallNodeOut1176, solveBallNodeOut1177, solveBallNodeOut1178, solveBallNodeOut1179,
    solveBallNodeOut1180, solveBallNodeOut1181, solveBallNodeOut1182, solveBallNodeOut1183] i 0

/-- **Every node of the panel `36` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks36 :
    ∀ i < 32, SolveBallNodeChecks 36 i (solveBallPanelOut36 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1152 solveBallOutputCheck_node1152,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1153 solveBallOutputCheck_node1153,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1154 solveBallOutputCheck_node1154,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1155 solveBallOutputCheck_node1155,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1156 solveBallOutputCheck_node1156,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1157 solveBallOutputCheck_node1157,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1158 solveBallOutputCheck_node1158,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1159 solveBallOutputCheck_node1159,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1160 solveBallOutputCheck_node1160,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1161 solveBallOutputCheck_node1161,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1162 solveBallOutputCheck_node1162,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1163 solveBallOutputCheck_node1163,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1164 solveBallOutputCheck_node1164,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1165 solveBallOutputCheck_node1165,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1166 solveBallOutputCheck_node1166,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1167 solveBallOutputCheck_node1167,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1168 solveBallOutputCheck_node1168,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1169 solveBallOutputCheck_node1169,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1170 solveBallOutputCheck_node1170,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1171 solveBallOutputCheck_node1171,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1172 solveBallOutputCheck_node1172,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1173 solveBallOutputCheck_node1173,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1174 solveBallOutputCheck_node1174,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1175 solveBallOutputCheck_node1175,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1176 solveBallOutputCheck_node1176,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1177 solveBallOutputCheck_node1177,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1178 solveBallOutputCheck_node1178,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1179 solveBallOutputCheck_node1179,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1180 solveBallOutputCheck_node1180,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1181 solveBallOutputCheck_node1181,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1182 solveBallOutputCheck_node1182,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1183 solveBallOutputCheck_node1183]

/-- The outputs of the block of the solve at the `32` nodes of the panel `36`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel36 : ∀ i < 32, solveBallOut 36 i = solveBallPanelOut36 i :=
  fun i hi ↦ (solveBallPanelChecks36 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `36`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum36 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 36 solveBallPanelOut36)

/-- The literal of the panel `36` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt36 : (solveBallPanelSum36 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 36 solveBallPanelOut36 := by
  cega

/-- **The sum of the rule on the panel `36`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 36` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum36 : (solveBallPanelSum36 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 36 + zBias 256 930 :=
  solveBallPanelSumInt36.trans
    (panelPairSumInt_eq solvePanelScale 64 930 36 solveBallOut_panel36)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
