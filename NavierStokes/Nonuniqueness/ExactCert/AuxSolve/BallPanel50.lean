/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes200
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes201
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes202
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes203
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 50 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `50` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut50`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks50`: `SolveBallNodeChecks 50 i (solveBallPanelOut50 i)` for `i < 32`.
  `solveBallOut_panel50`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum50`, `solveBallPanelSumInt50`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum50`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 50` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `1600 ≤ n ≤ 1631`, of the node modules
`BallNodes200.lean` to `BallNodes203.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `50`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut50 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut1600, solveBallNodeOut1601, solveBallNodeOut1602, solveBallNodeOut1603,
    solveBallNodeOut1604, solveBallNodeOut1605, solveBallNodeOut1606, solveBallNodeOut1607,
    solveBallNodeOut1608, solveBallNodeOut1609, solveBallNodeOut1610, solveBallNodeOut1611,
    solveBallNodeOut1612, solveBallNodeOut1613, solveBallNodeOut1614, solveBallNodeOut1615,
    solveBallNodeOut1616, solveBallNodeOut1617, solveBallNodeOut1618, solveBallNodeOut1619,
    solveBallNodeOut1620, solveBallNodeOut1621, solveBallNodeOut1622, solveBallNodeOut1623,
    solveBallNodeOut1624, solveBallNodeOut1625, solveBallNodeOut1626, solveBallNodeOut1627,
    solveBallNodeOut1628, solveBallNodeOut1629, solveBallNodeOut1630, solveBallNodeOut1631] i 0

/-- **Every node of the panel `50` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks50 :
    ∀ i < 32, SolveBallNodeChecks 50 i (solveBallPanelOut50 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1600 solveBallOutputCheck_node1600,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1601 solveBallOutputCheck_node1601,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1602 solveBallOutputCheck_node1602,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1603 solveBallOutputCheck_node1603,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1604 solveBallOutputCheck_node1604,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1605 solveBallOutputCheck_node1605,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1606 solveBallOutputCheck_node1606,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1607 solveBallOutputCheck_node1607,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1608 solveBallOutputCheck_node1608,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1609 solveBallOutputCheck_node1609,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1610 solveBallOutputCheck_node1610,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1611 solveBallOutputCheck_node1611,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1612 solveBallOutputCheck_node1612,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1613 solveBallOutputCheck_node1613,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1614 solveBallOutputCheck_node1614,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1615 solveBallOutputCheck_node1615,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1616 solveBallOutputCheck_node1616,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1617 solveBallOutputCheck_node1617,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1618 solveBallOutputCheck_node1618,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1619 solveBallOutputCheck_node1619,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1620 solveBallOutputCheck_node1620,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1621 solveBallOutputCheck_node1621,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1622 solveBallOutputCheck_node1622,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1623 solveBallOutputCheck_node1623,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1624 solveBallOutputCheck_node1624,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1625 solveBallOutputCheck_node1625,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1626 solveBallOutputCheck_node1626,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1627 solveBallOutputCheck_node1627,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1628 solveBallOutputCheck_node1628,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1629 solveBallOutputCheck_node1629,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1630 solveBallOutputCheck_node1630,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1631 solveBallOutputCheck_node1631]

/-- The outputs of the block of the solve at the `32` nodes of the panel `50`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel50 : ∀ i < 32, solveBallOut 50 i = solveBallPanelOut50 i :=
  fun i hi ↦ (solveBallPanelChecks50 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `50`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum50 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 50 solveBallPanelOut50)

/-- The literal of the panel `50` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt50 : (solveBallPanelSum50 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 50 solveBallPanelOut50 := by
  cega

/-- **The sum of the rule on the panel `50`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 50` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum50 : (solveBallPanelSum50 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 50 + zBias 256 930 :=
  solveBallPanelSumInt50.trans
    (panelPairSumInt_eq solvePanelScale 64 930 50 solveBallOut_panel50)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
