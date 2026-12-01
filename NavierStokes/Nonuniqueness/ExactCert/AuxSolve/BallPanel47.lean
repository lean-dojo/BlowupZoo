/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes188
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes189
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes190
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes191
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 47 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `47` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut47`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks47`: `SolveBallNodeChecks 47 i (solveBallPanelOut47 i)` for `i < 32`.
  `solveBallOut_panel47`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum47`, `solveBallPanelSumInt47`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum47`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 47` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `1504 ≤ n ≤ 1535`, of the node modules
`BallNodes188.lean` to `BallNodes191.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `47`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut47 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut1504, solveBallNodeOut1505, solveBallNodeOut1506, solveBallNodeOut1507,
    solveBallNodeOut1508, solveBallNodeOut1509, solveBallNodeOut1510, solveBallNodeOut1511,
    solveBallNodeOut1512, solveBallNodeOut1513, solveBallNodeOut1514, solveBallNodeOut1515,
    solveBallNodeOut1516, solveBallNodeOut1517, solveBallNodeOut1518, solveBallNodeOut1519,
    solveBallNodeOut1520, solveBallNodeOut1521, solveBallNodeOut1522, solveBallNodeOut1523,
    solveBallNodeOut1524, solveBallNodeOut1525, solveBallNodeOut1526, solveBallNodeOut1527,
    solveBallNodeOut1528, solveBallNodeOut1529, solveBallNodeOut1530, solveBallNodeOut1531,
    solveBallNodeOut1532, solveBallNodeOut1533, solveBallNodeOut1534, solveBallNodeOut1535] i 0

/-- **Every node of the panel `47` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks47 :
    ∀ i < 32, SolveBallNodeChecks 47 i (solveBallPanelOut47 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1504 solveBallOutputCheck_node1504,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1505 solveBallOutputCheck_node1505,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1506 solveBallOutputCheck_node1506,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1507 solveBallOutputCheck_node1507,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1508 solveBallOutputCheck_node1508,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1509 solveBallOutputCheck_node1509,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1510 solveBallOutputCheck_node1510,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1511 solveBallOutputCheck_node1511,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1512 solveBallOutputCheck_node1512,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1513 solveBallOutputCheck_node1513,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1514 solveBallOutputCheck_node1514,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1515 solveBallOutputCheck_node1515,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1516 solveBallOutputCheck_node1516,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1517 solveBallOutputCheck_node1517,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1518 solveBallOutputCheck_node1518,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1519 solveBallOutputCheck_node1519,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1520 solveBallOutputCheck_node1520,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1521 solveBallOutputCheck_node1521,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1522 solveBallOutputCheck_node1522,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1523 solveBallOutputCheck_node1523,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1524 solveBallOutputCheck_node1524,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1525 solveBallOutputCheck_node1525,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1526 solveBallOutputCheck_node1526,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1527 solveBallOutputCheck_node1527,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1528 solveBallOutputCheck_node1528,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1529 solveBallOutputCheck_node1529,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1530 solveBallOutputCheck_node1530,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1531 solveBallOutputCheck_node1531,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1532 solveBallOutputCheck_node1532,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1533 solveBallOutputCheck_node1533,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1534 solveBallOutputCheck_node1534,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1535 solveBallOutputCheck_node1535]

/-- The outputs of the block of the solve at the `32` nodes of the panel `47`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel47 : ∀ i < 32, solveBallOut 47 i = solveBallPanelOut47 i :=
  fun i hi ↦ (solveBallPanelChecks47 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `47`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum47 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 47 solveBallPanelOut47)

/-- The literal of the panel `47` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt47 : (solveBallPanelSum47 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 47 solveBallPanelOut47 := by
  cega

/-- **The sum of the rule on the panel `47`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 47` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum47 : (solveBallPanelSum47 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 47 + zBias 256 930 :=
  solveBallPanelSumInt47.trans
    (panelPairSumInt_eq solvePanelScale 64 930 47 solveBallOut_panel47)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
