/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes180
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes181
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes182
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes183
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 45 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `45` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut45`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks45`: `SolveBallNodeChecks 45 i (solveBallPanelOut45 i)` for `i < 32`.
  `solveBallOut_panel45`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum45`, `solveBallPanelSumInt45`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum45`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 45` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `1440 ≤ n ≤ 1471`, of the node modules
`BallNodes180.lean` to `BallNodes183.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `45`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut45 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut1440, solveBallNodeOut1441, solveBallNodeOut1442, solveBallNodeOut1443,
    solveBallNodeOut1444, solveBallNodeOut1445, solveBallNodeOut1446, solveBallNodeOut1447,
    solveBallNodeOut1448, solveBallNodeOut1449, solveBallNodeOut1450, solveBallNodeOut1451,
    solveBallNodeOut1452, solveBallNodeOut1453, solveBallNodeOut1454, solveBallNodeOut1455,
    solveBallNodeOut1456, solveBallNodeOut1457, solveBallNodeOut1458, solveBallNodeOut1459,
    solveBallNodeOut1460, solveBallNodeOut1461, solveBallNodeOut1462, solveBallNodeOut1463,
    solveBallNodeOut1464, solveBallNodeOut1465, solveBallNodeOut1466, solveBallNodeOut1467,
    solveBallNodeOut1468, solveBallNodeOut1469, solveBallNodeOut1470, solveBallNodeOut1471] i 0

/-- **Every node of the panel `45` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks45 :
    ∀ i < 32, SolveBallNodeChecks 45 i (solveBallPanelOut45 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1440 solveBallOutputCheck_node1440,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1441 solveBallOutputCheck_node1441,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1442 solveBallOutputCheck_node1442,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1443 solveBallOutputCheck_node1443,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1444 solveBallOutputCheck_node1444,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1445 solveBallOutputCheck_node1445,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1446 solveBallOutputCheck_node1446,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1447 solveBallOutputCheck_node1447,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1448 solveBallOutputCheck_node1448,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1449 solveBallOutputCheck_node1449,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1450 solveBallOutputCheck_node1450,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1451 solveBallOutputCheck_node1451,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1452 solveBallOutputCheck_node1452,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1453 solveBallOutputCheck_node1453,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1454 solveBallOutputCheck_node1454,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1455 solveBallOutputCheck_node1455,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1456 solveBallOutputCheck_node1456,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1457 solveBallOutputCheck_node1457,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1458 solveBallOutputCheck_node1458,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1459 solveBallOutputCheck_node1459,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1460 solveBallOutputCheck_node1460,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1461 solveBallOutputCheck_node1461,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1462 solveBallOutputCheck_node1462,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1463 solveBallOutputCheck_node1463,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1464 solveBallOutputCheck_node1464,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1465 solveBallOutputCheck_node1465,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1466 solveBallOutputCheck_node1466,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1467 solveBallOutputCheck_node1467,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1468 solveBallOutputCheck_node1468,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1469 solveBallOutputCheck_node1469,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1470 solveBallOutputCheck_node1470,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1471 solveBallOutputCheck_node1471]

/-- The outputs of the block of the solve at the `32` nodes of the panel `45`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel45 : ∀ i < 32, solveBallOut 45 i = solveBallPanelOut45 i :=
  fun i hi ↦ (solveBallPanelChecks45 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `45`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum45 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 45 solveBallPanelOut45)

/-- The literal of the panel `45` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt45 : (solveBallPanelSum45 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 45 solveBallPanelOut45 := by
  cega

/-- **The sum of the rule on the panel `45`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 45` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum45 : (solveBallPanelSum45 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 45 + zBias 256 930 :=
  solveBallPanelSumInt45.trans
    (panelPairSumInt_eq solvePanelScale 64 930 45 solveBallOut_panel45)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
