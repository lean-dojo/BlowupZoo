/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes208
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes209
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes210
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes211
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 52 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `52` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut52`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks52`: `SolveBallNodeChecks 52 i (solveBallPanelOut52 i)` for `i < 32`.
  `solveBallOut_panel52`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum52`, `solveBallPanelSumInt52`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum52`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 52` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `1664 ≤ n ≤ 1695`, of the node modules
`BallNodes208.lean` to `BallNodes211.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `52`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut52 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut1664, solveBallNodeOut1665, solveBallNodeOut1666, solveBallNodeOut1667,
    solveBallNodeOut1668, solveBallNodeOut1669, solveBallNodeOut1670, solveBallNodeOut1671,
    solveBallNodeOut1672, solveBallNodeOut1673, solveBallNodeOut1674, solveBallNodeOut1675,
    solveBallNodeOut1676, solveBallNodeOut1677, solveBallNodeOut1678, solveBallNodeOut1679,
    solveBallNodeOut1680, solveBallNodeOut1681, solveBallNodeOut1682, solveBallNodeOut1683,
    solveBallNodeOut1684, solveBallNodeOut1685, solveBallNodeOut1686, solveBallNodeOut1687,
    solveBallNodeOut1688, solveBallNodeOut1689, solveBallNodeOut1690, solveBallNodeOut1691,
    solveBallNodeOut1692, solveBallNodeOut1693, solveBallNodeOut1694, solveBallNodeOut1695] i 0

/-- **Every node of the panel `52` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks52 :
    ∀ i < 32, SolveBallNodeChecks 52 i (solveBallPanelOut52 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1664 solveBallOutputCheck_node1664,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1665 solveBallOutputCheck_node1665,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1666 solveBallOutputCheck_node1666,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1667 solveBallOutputCheck_node1667,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1668 solveBallOutputCheck_node1668,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1669 solveBallOutputCheck_node1669,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1670 solveBallOutputCheck_node1670,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1671 solveBallOutputCheck_node1671,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1672 solveBallOutputCheck_node1672,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1673 solveBallOutputCheck_node1673,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1674 solveBallOutputCheck_node1674,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1675 solveBallOutputCheck_node1675,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1676 solveBallOutputCheck_node1676,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1677 solveBallOutputCheck_node1677,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1678 solveBallOutputCheck_node1678,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1679 solveBallOutputCheck_node1679,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1680 solveBallOutputCheck_node1680,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1681 solveBallOutputCheck_node1681,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1682 solveBallOutputCheck_node1682,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1683 solveBallOutputCheck_node1683,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1684 solveBallOutputCheck_node1684,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1685 solveBallOutputCheck_node1685,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1686 solveBallOutputCheck_node1686,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1687 solveBallOutputCheck_node1687,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1688 solveBallOutputCheck_node1688,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1689 solveBallOutputCheck_node1689,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1690 solveBallOutputCheck_node1690,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1691 solveBallOutputCheck_node1691,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1692 solveBallOutputCheck_node1692,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1693 solveBallOutputCheck_node1693,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1694 solveBallOutputCheck_node1694,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1695 solveBallOutputCheck_node1695]

/-- The outputs of the block of the solve at the `32` nodes of the panel `52`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel52 : ∀ i < 32, solveBallOut 52 i = solveBallPanelOut52 i :=
  fun i hi ↦ (solveBallPanelChecks52 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `52`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum52 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 52 solveBallPanelOut52)

/-- The literal of the panel `52` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt52 : (solveBallPanelSum52 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 52 solveBallPanelOut52 := by
  cega

/-- **The sum of the rule on the panel `52`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 52` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum52 : (solveBallPanelSum52 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 52 + zBias 256 930 :=
  solveBallPanelSumInt52.trans
    (panelPairSumInt_eq solvePanelScale 64 930 52 solveBallOut_panel52)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
