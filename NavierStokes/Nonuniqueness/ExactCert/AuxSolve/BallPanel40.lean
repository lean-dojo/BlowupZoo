/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes160
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes161
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes162
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes163
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 40 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `40` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut40`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks40`: `SolveBallNodeChecks 40 i (solveBallPanelOut40 i)` for `i < 32`.
  `solveBallOut_panel40`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum40`, `solveBallPanelSumInt40`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum40`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 40` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `1280 ≤ n ≤ 1311`, of the node modules
`BallNodes160.lean` to `BallNodes163.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `40`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut40 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut1280, solveBallNodeOut1281, solveBallNodeOut1282, solveBallNodeOut1283,
    solveBallNodeOut1284, solveBallNodeOut1285, solveBallNodeOut1286, solveBallNodeOut1287,
    solveBallNodeOut1288, solveBallNodeOut1289, solveBallNodeOut1290, solveBallNodeOut1291,
    solveBallNodeOut1292, solveBallNodeOut1293, solveBallNodeOut1294, solveBallNodeOut1295,
    solveBallNodeOut1296, solveBallNodeOut1297, solveBallNodeOut1298, solveBallNodeOut1299,
    solveBallNodeOut1300, solveBallNodeOut1301, solveBallNodeOut1302, solveBallNodeOut1303,
    solveBallNodeOut1304, solveBallNodeOut1305, solveBallNodeOut1306, solveBallNodeOut1307,
    solveBallNodeOut1308, solveBallNodeOut1309, solveBallNodeOut1310, solveBallNodeOut1311] i 0

/-- **Every node of the panel `40` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks40 :
    ∀ i < 32, SolveBallNodeChecks 40 i (solveBallPanelOut40 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1280 solveBallOutputCheck_node1280,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1281 solveBallOutputCheck_node1281,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1282 solveBallOutputCheck_node1282,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1283 solveBallOutputCheck_node1283,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1284 solveBallOutputCheck_node1284,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1285 solveBallOutputCheck_node1285,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1286 solveBallOutputCheck_node1286,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1287 solveBallOutputCheck_node1287,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1288 solveBallOutputCheck_node1288,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1289 solveBallOutputCheck_node1289,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1290 solveBallOutputCheck_node1290,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1291 solveBallOutputCheck_node1291,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1292 solveBallOutputCheck_node1292,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1293 solveBallOutputCheck_node1293,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1294 solveBallOutputCheck_node1294,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1295 solveBallOutputCheck_node1295,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1296 solveBallOutputCheck_node1296,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1297 solveBallOutputCheck_node1297,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1298 solveBallOutputCheck_node1298,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1299 solveBallOutputCheck_node1299,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1300 solveBallOutputCheck_node1300,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1301 solveBallOutputCheck_node1301,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1302 solveBallOutputCheck_node1302,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1303 solveBallOutputCheck_node1303,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1304 solveBallOutputCheck_node1304,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1305 solveBallOutputCheck_node1305,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1306 solveBallOutputCheck_node1306,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1307 solveBallOutputCheck_node1307,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1308 solveBallOutputCheck_node1308,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1309 solveBallOutputCheck_node1309,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1310 solveBallOutputCheck_node1310,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1311 solveBallOutputCheck_node1311]

/-- The outputs of the block of the solve at the `32` nodes of the panel `40`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel40 : ∀ i < 32, solveBallOut 40 i = solveBallPanelOut40 i :=
  fun i hi ↦ (solveBallPanelChecks40 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `40`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum40 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 40 solveBallPanelOut40)

/-- The literal of the panel `40` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt40 : (solveBallPanelSum40 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 40 solveBallPanelOut40 := by
  cega

/-- **The sum of the rule on the panel `40`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 40` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum40 : (solveBallPanelSum40 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 40 + zBias 256 930 :=
  solveBallPanelSumInt40.trans
    (panelPairSumInt_eq solvePanelScale 64 930 40 solveBallOut_panel40)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
