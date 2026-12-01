/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes196
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes197
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes198
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes199
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 49 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `49` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut49`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks49`: `SolveBallNodeChecks 49 i (solveBallPanelOut49 i)` for `i < 32`.
  `solveBallOut_panel49`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum49`, `solveBallPanelSumInt49`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum49`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 49` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `1568 ≤ n ≤ 1599`, of the node modules
`BallNodes196.lean` to `BallNodes199.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `49`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut49 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut1568, solveBallNodeOut1569, solveBallNodeOut1570, solveBallNodeOut1571,
    solveBallNodeOut1572, solveBallNodeOut1573, solveBallNodeOut1574, solveBallNodeOut1575,
    solveBallNodeOut1576, solveBallNodeOut1577, solveBallNodeOut1578, solveBallNodeOut1579,
    solveBallNodeOut1580, solveBallNodeOut1581, solveBallNodeOut1582, solveBallNodeOut1583,
    solveBallNodeOut1584, solveBallNodeOut1585, solveBallNodeOut1586, solveBallNodeOut1587,
    solveBallNodeOut1588, solveBallNodeOut1589, solveBallNodeOut1590, solveBallNodeOut1591,
    solveBallNodeOut1592, solveBallNodeOut1593, solveBallNodeOut1594, solveBallNodeOut1595,
    solveBallNodeOut1596, solveBallNodeOut1597, solveBallNodeOut1598, solveBallNodeOut1599] i 0

/-- **Every node of the panel `49` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks49 :
    ∀ i < 32, SolveBallNodeChecks 49 i (solveBallPanelOut49 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1568 solveBallOutputCheck_node1568,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1569 solveBallOutputCheck_node1569,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1570 solveBallOutputCheck_node1570,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1571 solveBallOutputCheck_node1571,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1572 solveBallOutputCheck_node1572,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1573 solveBallOutputCheck_node1573,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1574 solveBallOutputCheck_node1574,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1575 solveBallOutputCheck_node1575,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1576 solveBallOutputCheck_node1576,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1577 solveBallOutputCheck_node1577,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1578 solveBallOutputCheck_node1578,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1579 solveBallOutputCheck_node1579,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1580 solveBallOutputCheck_node1580,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1581 solveBallOutputCheck_node1581,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1582 solveBallOutputCheck_node1582,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1583 solveBallOutputCheck_node1583,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1584 solveBallOutputCheck_node1584,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1585 solveBallOutputCheck_node1585,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1586 solveBallOutputCheck_node1586,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1587 solveBallOutputCheck_node1587,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1588 solveBallOutputCheck_node1588,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1589 solveBallOutputCheck_node1589,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1590 solveBallOutputCheck_node1590,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1591 solveBallOutputCheck_node1591,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1592 solveBallOutputCheck_node1592,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1593 solveBallOutputCheck_node1593,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1594 solveBallOutputCheck_node1594,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1595 solveBallOutputCheck_node1595,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1596 solveBallOutputCheck_node1596,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1597 solveBallOutputCheck_node1597,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1598 solveBallOutputCheck_node1598,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1599 solveBallOutputCheck_node1599]

/-- The outputs of the block of the solve at the `32` nodes of the panel `49`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel49 : ∀ i < 32, solveBallOut 49 i = solveBallPanelOut49 i :=
  fun i hi ↦ (solveBallPanelChecks49 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `49`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum49 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 49 solveBallPanelOut49)

/-- The literal of the panel `49` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt49 : (solveBallPanelSum49 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 49 solveBallPanelOut49 := by
  cega

/-- **The sum of the rule on the panel `49`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 49` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum49 : (solveBallPanelSum49 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 49 + zBias 256 930 :=
  solveBallPanelSumInt49.trans
    (panelPairSumInt_eq solvePanelScale 64 930 49 solveBallOut_panel49)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
