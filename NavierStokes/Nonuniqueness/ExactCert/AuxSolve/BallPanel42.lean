/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes168
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes169
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes170
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes171
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 42 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `42` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut42`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks42`: `SolveBallNodeChecks 42 i (solveBallPanelOut42 i)` for `i < 32`.
  `solveBallOut_panel42`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum42`, `solveBallPanelSumInt42`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum42`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 42` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `1344 ≤ n ≤ 1375`, of the node modules
`BallNodes168.lean` to `BallNodes171.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `42`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut42 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut1344, solveBallNodeOut1345, solveBallNodeOut1346, solveBallNodeOut1347,
    solveBallNodeOut1348, solveBallNodeOut1349, solveBallNodeOut1350, solveBallNodeOut1351,
    solveBallNodeOut1352, solveBallNodeOut1353, solveBallNodeOut1354, solveBallNodeOut1355,
    solveBallNodeOut1356, solveBallNodeOut1357, solveBallNodeOut1358, solveBallNodeOut1359,
    solveBallNodeOut1360, solveBallNodeOut1361, solveBallNodeOut1362, solveBallNodeOut1363,
    solveBallNodeOut1364, solveBallNodeOut1365, solveBallNodeOut1366, solveBallNodeOut1367,
    solveBallNodeOut1368, solveBallNodeOut1369, solveBallNodeOut1370, solveBallNodeOut1371,
    solveBallNodeOut1372, solveBallNodeOut1373, solveBallNodeOut1374, solveBallNodeOut1375] i 0

/-- **Every node of the panel `42` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks42 :
    ∀ i < 32, SolveBallNodeChecks 42 i (solveBallPanelOut42 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1344 solveBallOutputCheck_node1344,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1345 solveBallOutputCheck_node1345,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1346 solveBallOutputCheck_node1346,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1347 solveBallOutputCheck_node1347,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1348 solveBallOutputCheck_node1348,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1349 solveBallOutputCheck_node1349,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1350 solveBallOutputCheck_node1350,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1351 solveBallOutputCheck_node1351,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1352 solveBallOutputCheck_node1352,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1353 solveBallOutputCheck_node1353,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1354 solveBallOutputCheck_node1354,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1355 solveBallOutputCheck_node1355,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1356 solveBallOutputCheck_node1356,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1357 solveBallOutputCheck_node1357,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1358 solveBallOutputCheck_node1358,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1359 solveBallOutputCheck_node1359,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1360 solveBallOutputCheck_node1360,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1361 solveBallOutputCheck_node1361,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1362 solveBallOutputCheck_node1362,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1363 solveBallOutputCheck_node1363,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1364 solveBallOutputCheck_node1364,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1365 solveBallOutputCheck_node1365,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1366 solveBallOutputCheck_node1366,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1367 solveBallOutputCheck_node1367,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1368 solveBallOutputCheck_node1368,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1369 solveBallOutputCheck_node1369,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1370 solveBallOutputCheck_node1370,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1371 solveBallOutputCheck_node1371,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1372 solveBallOutputCheck_node1372,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1373 solveBallOutputCheck_node1373,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1374 solveBallOutputCheck_node1374,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1375 solveBallOutputCheck_node1375]

/-- The outputs of the block of the solve at the `32` nodes of the panel `42`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel42 : ∀ i < 32, solveBallOut 42 i = solveBallPanelOut42 i :=
  fun i hi ↦ (solveBallPanelChecks42 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `42`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum42 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 42 solveBallPanelOut42)

/-- The literal of the panel `42` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt42 : (solveBallPanelSum42 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 42 solveBallPanelOut42 := by
  cega

/-- **The sum of the rule on the panel `42`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 42` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum42 : (solveBallPanelSum42 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 42 + zBias 256 930 :=
  solveBallPanelSumInt42.trans
    (panelPairSumInt_eq solvePanelScale 64 930 42 solveBallOut_panel42)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
