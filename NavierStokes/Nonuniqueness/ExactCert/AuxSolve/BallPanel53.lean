/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes212
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes213
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes214
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes215
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 53 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `53` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut53`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks53`: `SolveBallNodeChecks 53 i (solveBallPanelOut53 i)` for `i < 32`.
  `solveBallOut_panel53`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum53`, `solveBallPanelSumInt53`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum53`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 53` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `1696 ≤ n ≤ 1727`, of the node modules
`BallNodes212.lean` to `BallNodes215.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `53`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut53 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut1696, solveBallNodeOut1697, solveBallNodeOut1698, solveBallNodeOut1699,
    solveBallNodeOut1700, solveBallNodeOut1701, solveBallNodeOut1702, solveBallNodeOut1703,
    solveBallNodeOut1704, solveBallNodeOut1705, solveBallNodeOut1706, solveBallNodeOut1707,
    solveBallNodeOut1708, solveBallNodeOut1709, solveBallNodeOut1710, solveBallNodeOut1711,
    solveBallNodeOut1712, solveBallNodeOut1713, solveBallNodeOut1714, solveBallNodeOut1715,
    solveBallNodeOut1716, solveBallNodeOut1717, solveBallNodeOut1718, solveBallNodeOut1719,
    solveBallNodeOut1720, solveBallNodeOut1721, solveBallNodeOut1722, solveBallNodeOut1723,
    solveBallNodeOut1724, solveBallNodeOut1725, solveBallNodeOut1726, solveBallNodeOut1727] i 0

/-- **Every node of the panel `53` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks53 :
    ∀ i < 32, SolveBallNodeChecks 53 i (solveBallPanelOut53 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1696 solveBallOutputCheck_node1696,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1697 solveBallOutputCheck_node1697,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1698 solveBallOutputCheck_node1698,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1699 solveBallOutputCheck_node1699,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1700 solveBallOutputCheck_node1700,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1701 solveBallOutputCheck_node1701,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1702 solveBallOutputCheck_node1702,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1703 solveBallOutputCheck_node1703,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1704 solveBallOutputCheck_node1704,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1705 solveBallOutputCheck_node1705,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1706 solveBallOutputCheck_node1706,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1707 solveBallOutputCheck_node1707,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1708 solveBallOutputCheck_node1708,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1709 solveBallOutputCheck_node1709,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1710 solveBallOutputCheck_node1710,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1711 solveBallOutputCheck_node1711,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1712 solveBallOutputCheck_node1712,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1713 solveBallOutputCheck_node1713,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1714 solveBallOutputCheck_node1714,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1715 solveBallOutputCheck_node1715,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1716 solveBallOutputCheck_node1716,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1717 solveBallOutputCheck_node1717,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1718 solveBallOutputCheck_node1718,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1719 solveBallOutputCheck_node1719,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1720 solveBallOutputCheck_node1720,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1721 solveBallOutputCheck_node1721,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1722 solveBallOutputCheck_node1722,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1723 solveBallOutputCheck_node1723,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1724 solveBallOutputCheck_node1724,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1725 solveBallOutputCheck_node1725,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1726 solveBallOutputCheck_node1726,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1727 solveBallOutputCheck_node1727]

/-- The outputs of the block of the solve at the `32` nodes of the panel `53`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel53 : ∀ i < 32, solveBallOut 53 i = solveBallPanelOut53 i :=
  fun i hi ↦ (solveBallPanelChecks53 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `53`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum53 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 53 solveBallPanelOut53)

/-- The literal of the panel `53` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt53 : (solveBallPanelSum53 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 53 solveBallPanelOut53 := by
  cega

/-- **The sum of the rule on the panel `53`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 53` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum53 : (solveBallPanelSum53 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 53 + zBias 256 930 :=
  solveBallPanelSumInt53.trans
    (panelPairSumInt_eq solvePanelScale 64 930 53 solveBallOut_panel53)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
