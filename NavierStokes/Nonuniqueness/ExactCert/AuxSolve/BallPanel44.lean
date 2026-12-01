/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes176
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes177
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes178
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes179
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 44 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `44` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut44`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks44`: `SolveBallNodeChecks 44 i (solveBallPanelOut44 i)` for `i < 32`.
  `solveBallOut_panel44`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum44`, `solveBallPanelSumInt44`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum44`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 44` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `1408 ≤ n ≤ 1439`, of the node modules
`BallNodes176.lean` to `BallNodes179.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `44`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut44 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut1408, solveBallNodeOut1409, solveBallNodeOut1410, solveBallNodeOut1411,
    solveBallNodeOut1412, solveBallNodeOut1413, solveBallNodeOut1414, solveBallNodeOut1415,
    solveBallNodeOut1416, solveBallNodeOut1417, solveBallNodeOut1418, solveBallNodeOut1419,
    solveBallNodeOut1420, solveBallNodeOut1421, solveBallNodeOut1422, solveBallNodeOut1423,
    solveBallNodeOut1424, solveBallNodeOut1425, solveBallNodeOut1426, solveBallNodeOut1427,
    solveBallNodeOut1428, solveBallNodeOut1429, solveBallNodeOut1430, solveBallNodeOut1431,
    solveBallNodeOut1432, solveBallNodeOut1433, solveBallNodeOut1434, solveBallNodeOut1435,
    solveBallNodeOut1436, solveBallNodeOut1437, solveBallNodeOut1438, solveBallNodeOut1439] i 0

/-- **Every node of the panel `44` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks44 :
    ∀ i < 32, SolveBallNodeChecks 44 i (solveBallPanelOut44 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1408 solveBallOutputCheck_node1408,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1409 solveBallOutputCheck_node1409,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1410 solveBallOutputCheck_node1410,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1411 solveBallOutputCheck_node1411,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1412 solveBallOutputCheck_node1412,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1413 solveBallOutputCheck_node1413,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1414 solveBallOutputCheck_node1414,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1415 solveBallOutputCheck_node1415,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1416 solveBallOutputCheck_node1416,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1417 solveBallOutputCheck_node1417,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1418 solveBallOutputCheck_node1418,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1419 solveBallOutputCheck_node1419,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1420 solveBallOutputCheck_node1420,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1421 solveBallOutputCheck_node1421,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1422 solveBallOutputCheck_node1422,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1423 solveBallOutputCheck_node1423,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1424 solveBallOutputCheck_node1424,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1425 solveBallOutputCheck_node1425,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1426 solveBallOutputCheck_node1426,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1427 solveBallOutputCheck_node1427,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1428 solveBallOutputCheck_node1428,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1429 solveBallOutputCheck_node1429,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1430 solveBallOutputCheck_node1430,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1431 solveBallOutputCheck_node1431,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1432 solveBallOutputCheck_node1432,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1433 solveBallOutputCheck_node1433,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1434 solveBallOutputCheck_node1434,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1435 solveBallOutputCheck_node1435,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1436 solveBallOutputCheck_node1436,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1437 solveBallOutputCheck_node1437,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1438 solveBallOutputCheck_node1438,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1439 solveBallOutputCheck_node1439]

/-- The outputs of the block of the solve at the `32` nodes of the panel `44`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel44 : ∀ i < 32, solveBallOut 44 i = solveBallPanelOut44 i :=
  fun i hi ↦ (solveBallPanelChecks44 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `44`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum44 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 44 solveBallPanelOut44)

/-- The literal of the panel `44` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt44 : (solveBallPanelSum44 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 44 solveBallPanelOut44 := by
  cega

/-- **The sum of the rule on the panel `44`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 44` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum44 : (solveBallPanelSum44 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 44 + zBias 256 930 :=
  solveBallPanelSumInt44.trans
    (panelPairSumInt_eq solvePanelScale 64 930 44 solveBallOut_panel44)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
