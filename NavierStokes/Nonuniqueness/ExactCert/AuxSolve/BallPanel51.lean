/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes204
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes205
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes206
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes207
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 51 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `51` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut51`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks51`: `SolveBallNodeChecks 51 i (solveBallPanelOut51 i)` for `i < 32`.
  `solveBallOut_panel51`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum51`, `solveBallPanelSumInt51`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum51`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 51` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `1632 ≤ n ≤ 1663`, of the node modules
`BallNodes204.lean` to `BallNodes207.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `51`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut51 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut1632, solveBallNodeOut1633, solveBallNodeOut1634, solveBallNodeOut1635,
    solveBallNodeOut1636, solveBallNodeOut1637, solveBallNodeOut1638, solveBallNodeOut1639,
    solveBallNodeOut1640, solveBallNodeOut1641, solveBallNodeOut1642, solveBallNodeOut1643,
    solveBallNodeOut1644, solveBallNodeOut1645, solveBallNodeOut1646, solveBallNodeOut1647,
    solveBallNodeOut1648, solveBallNodeOut1649, solveBallNodeOut1650, solveBallNodeOut1651,
    solveBallNodeOut1652, solveBallNodeOut1653, solveBallNodeOut1654, solveBallNodeOut1655,
    solveBallNodeOut1656, solveBallNodeOut1657, solveBallNodeOut1658, solveBallNodeOut1659,
    solveBallNodeOut1660, solveBallNodeOut1661, solveBallNodeOut1662, solveBallNodeOut1663] i 0

/-- **Every node of the panel `51` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks51 :
    ∀ i < 32, SolveBallNodeChecks 51 i (solveBallPanelOut51 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1632 solveBallOutputCheck_node1632,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1633 solveBallOutputCheck_node1633,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1634 solveBallOutputCheck_node1634,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1635 solveBallOutputCheck_node1635,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1636 solveBallOutputCheck_node1636,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1637 solveBallOutputCheck_node1637,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1638 solveBallOutputCheck_node1638,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1639 solveBallOutputCheck_node1639,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1640 solveBallOutputCheck_node1640,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1641 solveBallOutputCheck_node1641,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1642 solveBallOutputCheck_node1642,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1643 solveBallOutputCheck_node1643,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1644 solveBallOutputCheck_node1644,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1645 solveBallOutputCheck_node1645,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1646 solveBallOutputCheck_node1646,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1647 solveBallOutputCheck_node1647,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1648 solveBallOutputCheck_node1648,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1649 solveBallOutputCheck_node1649,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1650 solveBallOutputCheck_node1650,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1651 solveBallOutputCheck_node1651,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1652 solveBallOutputCheck_node1652,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1653 solveBallOutputCheck_node1653,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1654 solveBallOutputCheck_node1654,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1655 solveBallOutputCheck_node1655,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1656 solveBallOutputCheck_node1656,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1657 solveBallOutputCheck_node1657,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1658 solveBallOutputCheck_node1658,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1659 solveBallOutputCheck_node1659,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1660 solveBallOutputCheck_node1660,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1661 solveBallOutputCheck_node1661,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1662 solveBallOutputCheck_node1662,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1663 solveBallOutputCheck_node1663]

/-- The outputs of the block of the solve at the `32` nodes of the panel `51`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel51 : ∀ i < 32, solveBallOut 51 i = solveBallPanelOut51 i :=
  fun i hi ↦ (solveBallPanelChecks51 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `51`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum51 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 51 solveBallPanelOut51)

/-- The literal of the panel `51` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt51 : (solveBallPanelSum51 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 51 solveBallPanelOut51 := by
  cega

/-- **The sum of the rule on the panel `51`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 51` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum51 : (solveBallPanelSum51 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 51 + zBias 256 930 :=
  solveBallPanelSumInt51.trans
    (panelPairSumInt_eq solvePanelScale 64 930 51 solveBallOut_panel51)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
