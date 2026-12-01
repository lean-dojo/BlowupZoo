/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes156
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes157
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes158
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes159
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 39 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `39` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut39`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks39`: `SolveBallNodeChecks 39 i (solveBallPanelOut39 i)` for `i < 32`.
  `solveBallOut_panel39`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum39`, `solveBallPanelSumInt39`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum39`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 39` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `1248 ≤ n ≤ 1279`, of the node modules
`BallNodes156.lean` to `BallNodes159.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `39`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut39 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut1248, solveBallNodeOut1249, solveBallNodeOut1250, solveBallNodeOut1251,
    solveBallNodeOut1252, solveBallNodeOut1253, solveBallNodeOut1254, solveBallNodeOut1255,
    solveBallNodeOut1256, solveBallNodeOut1257, solveBallNodeOut1258, solveBallNodeOut1259,
    solveBallNodeOut1260, solveBallNodeOut1261, solveBallNodeOut1262, solveBallNodeOut1263,
    solveBallNodeOut1264, solveBallNodeOut1265, solveBallNodeOut1266, solveBallNodeOut1267,
    solveBallNodeOut1268, solveBallNodeOut1269, solveBallNodeOut1270, solveBallNodeOut1271,
    solveBallNodeOut1272, solveBallNodeOut1273, solveBallNodeOut1274, solveBallNodeOut1275,
    solveBallNodeOut1276, solveBallNodeOut1277, solveBallNodeOut1278, solveBallNodeOut1279] i 0

/-- **Every node of the panel `39` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks39 :
    ∀ i < 32, SolveBallNodeChecks 39 i (solveBallPanelOut39 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1248 solveBallOutputCheck_node1248,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1249 solveBallOutputCheck_node1249,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1250 solveBallOutputCheck_node1250,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1251 solveBallOutputCheck_node1251,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1252 solveBallOutputCheck_node1252,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1253 solveBallOutputCheck_node1253,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1254 solveBallOutputCheck_node1254,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1255 solveBallOutputCheck_node1255,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1256 solveBallOutputCheck_node1256,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1257 solveBallOutputCheck_node1257,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1258 solveBallOutputCheck_node1258,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1259 solveBallOutputCheck_node1259,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1260 solveBallOutputCheck_node1260,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1261 solveBallOutputCheck_node1261,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1262 solveBallOutputCheck_node1262,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1263 solveBallOutputCheck_node1263,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1264 solveBallOutputCheck_node1264,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1265 solveBallOutputCheck_node1265,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1266 solveBallOutputCheck_node1266,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1267 solveBallOutputCheck_node1267,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1268 solveBallOutputCheck_node1268,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1269 solveBallOutputCheck_node1269,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1270 solveBallOutputCheck_node1270,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1271 solveBallOutputCheck_node1271,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1272 solveBallOutputCheck_node1272,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1273 solveBallOutputCheck_node1273,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1274 solveBallOutputCheck_node1274,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1275 solveBallOutputCheck_node1275,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1276 solveBallOutputCheck_node1276,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1277 solveBallOutputCheck_node1277,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1278 solveBallOutputCheck_node1278,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1279 solveBallOutputCheck_node1279]

/-- The outputs of the block of the solve at the `32` nodes of the panel `39`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel39 : ∀ i < 32, solveBallOut 39 i = solveBallPanelOut39 i :=
  fun i hi ↦ (solveBallPanelChecks39 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `39`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum39 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 39 solveBallPanelOut39)

/-- The literal of the panel `39` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt39 : (solveBallPanelSum39 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 39 solveBallPanelOut39 := by
  cega

/-- **The sum of the rule on the panel `39`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 39` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum39 : (solveBallPanelSum39 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 39 + zBias 256 930 :=
  solveBallPanelSumInt39.trans
    (panelPairSumInt_eq solvePanelScale 64 930 39 solveBallOut_panel39)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
