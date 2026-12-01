/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes148
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes149
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes150
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes151
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 37 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `37` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut37`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks37`: `SolveBallNodeChecks 37 i (solveBallPanelOut37 i)` for `i < 32`.
  `solveBallOut_panel37`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum37`, `solveBallPanelSumInt37`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum37`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 37` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `1184 ≤ n ≤ 1215`, of the node modules
`BallNodes148.lean` to `BallNodes151.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `37`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut37 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut1184, solveBallNodeOut1185, solveBallNodeOut1186, solveBallNodeOut1187,
    solveBallNodeOut1188, solveBallNodeOut1189, solveBallNodeOut1190, solveBallNodeOut1191,
    solveBallNodeOut1192, solveBallNodeOut1193, solveBallNodeOut1194, solveBallNodeOut1195,
    solveBallNodeOut1196, solveBallNodeOut1197, solveBallNodeOut1198, solveBallNodeOut1199,
    solveBallNodeOut1200, solveBallNodeOut1201, solveBallNodeOut1202, solveBallNodeOut1203,
    solveBallNodeOut1204, solveBallNodeOut1205, solveBallNodeOut1206, solveBallNodeOut1207,
    solveBallNodeOut1208, solveBallNodeOut1209, solveBallNodeOut1210, solveBallNodeOut1211,
    solveBallNodeOut1212, solveBallNodeOut1213, solveBallNodeOut1214, solveBallNodeOut1215] i 0

/-- **Every node of the panel `37` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks37 :
    ∀ i < 32, SolveBallNodeChecks 37 i (solveBallPanelOut37 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1184 solveBallOutputCheck_node1184,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1185 solveBallOutputCheck_node1185,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1186 solveBallOutputCheck_node1186,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1187 solveBallOutputCheck_node1187,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1188 solveBallOutputCheck_node1188,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1189 solveBallOutputCheck_node1189,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1190 solveBallOutputCheck_node1190,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1191 solveBallOutputCheck_node1191,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1192 solveBallOutputCheck_node1192,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1193 solveBallOutputCheck_node1193,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1194 solveBallOutputCheck_node1194,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1195 solveBallOutputCheck_node1195,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1196 solveBallOutputCheck_node1196,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1197 solveBallOutputCheck_node1197,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1198 solveBallOutputCheck_node1198,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1199 solveBallOutputCheck_node1199,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1200 solveBallOutputCheck_node1200,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1201 solveBallOutputCheck_node1201,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1202 solveBallOutputCheck_node1202,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1203 solveBallOutputCheck_node1203,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1204 solveBallOutputCheck_node1204,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1205 solveBallOutputCheck_node1205,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1206 solveBallOutputCheck_node1206,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1207 solveBallOutputCheck_node1207,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1208 solveBallOutputCheck_node1208,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1209 solveBallOutputCheck_node1209,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1210 solveBallOutputCheck_node1210,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1211 solveBallOutputCheck_node1211,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1212 solveBallOutputCheck_node1212,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1213 solveBallOutputCheck_node1213,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1214 solveBallOutputCheck_node1214,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1215 solveBallOutputCheck_node1215]

/-- The outputs of the block of the solve at the `32` nodes of the panel `37`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel37 : ∀ i < 32, solveBallOut 37 i = solveBallPanelOut37 i :=
  fun i hi ↦ (solveBallPanelChecks37 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `37`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum37 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 37 solveBallPanelOut37)

/-- The literal of the panel `37` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt37 : (solveBallPanelSum37 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 37 solveBallPanelOut37 := by
  cega

/-- **The sum of the rule on the panel `37`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 37` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum37 : (solveBallPanelSum37 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 37 + zBias 256 930 :=
  solveBallPanelSumInt37.trans
    (panelPairSumInt_eq solvePanelScale 64 930 37 solveBallOut_panel37)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
