/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes184
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes185
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes186
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes187
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 46 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `46` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut46`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks46`: `SolveBallNodeChecks 46 i (solveBallPanelOut46 i)` for `i < 32`.
  `solveBallOut_panel46`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum46`, `solveBallPanelSumInt46`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum46`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 46` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `1472 ≤ n ≤ 1503`, of the node modules
`BallNodes184.lean` to `BallNodes187.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `46`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut46 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut1472, solveBallNodeOut1473, solveBallNodeOut1474, solveBallNodeOut1475,
    solveBallNodeOut1476, solveBallNodeOut1477, solveBallNodeOut1478, solveBallNodeOut1479,
    solveBallNodeOut1480, solveBallNodeOut1481, solveBallNodeOut1482, solveBallNodeOut1483,
    solveBallNodeOut1484, solveBallNodeOut1485, solveBallNodeOut1486, solveBallNodeOut1487,
    solveBallNodeOut1488, solveBallNodeOut1489, solveBallNodeOut1490, solveBallNodeOut1491,
    solveBallNodeOut1492, solveBallNodeOut1493, solveBallNodeOut1494, solveBallNodeOut1495,
    solveBallNodeOut1496, solveBallNodeOut1497, solveBallNodeOut1498, solveBallNodeOut1499,
    solveBallNodeOut1500, solveBallNodeOut1501, solveBallNodeOut1502, solveBallNodeOut1503] i 0

/-- **Every node of the panel `46` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks46 :
    ∀ i < 32, SolveBallNodeChecks 46 i (solveBallPanelOut46 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1472 solveBallOutputCheck_node1472,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1473 solveBallOutputCheck_node1473,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1474 solveBallOutputCheck_node1474,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1475 solveBallOutputCheck_node1475,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1476 solveBallOutputCheck_node1476,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1477 solveBallOutputCheck_node1477,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1478 solveBallOutputCheck_node1478,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1479 solveBallOutputCheck_node1479,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1480 solveBallOutputCheck_node1480,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1481 solveBallOutputCheck_node1481,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1482 solveBallOutputCheck_node1482,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1483 solveBallOutputCheck_node1483,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1484 solveBallOutputCheck_node1484,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1485 solveBallOutputCheck_node1485,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1486 solveBallOutputCheck_node1486,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1487 solveBallOutputCheck_node1487,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1488 solveBallOutputCheck_node1488,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1489 solveBallOutputCheck_node1489,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1490 solveBallOutputCheck_node1490,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1491 solveBallOutputCheck_node1491,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1492 solveBallOutputCheck_node1492,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1493 solveBallOutputCheck_node1493,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1494 solveBallOutputCheck_node1494,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1495 solveBallOutputCheck_node1495,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1496 solveBallOutputCheck_node1496,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1497 solveBallOutputCheck_node1497,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1498 solveBallOutputCheck_node1498,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1499 solveBallOutputCheck_node1499,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1500 solveBallOutputCheck_node1500,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1501 solveBallOutputCheck_node1501,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1502 solveBallOutputCheck_node1502,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1503 solveBallOutputCheck_node1503]

/-- The outputs of the block of the solve at the `32` nodes of the panel `46`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel46 : ∀ i < 32, solveBallOut 46 i = solveBallPanelOut46 i :=
  fun i hi ↦ (solveBallPanelChecks46 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `46`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum46 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 46 solveBallPanelOut46)

/-- The literal of the panel `46` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt46 : (solveBallPanelSum46 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 46 solveBallPanelOut46 := by
  cega

/-- **The sum of the rule on the panel `46`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 46` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum46 : (solveBallPanelSum46 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 46 + zBias 256 930 :=
  solveBallPanelSumInt46.trans
    (panelPairSumInt_eq solvePanelScale 64 930 46 solveBallOut_panel46)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
