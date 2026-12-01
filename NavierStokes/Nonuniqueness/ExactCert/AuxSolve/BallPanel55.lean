/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes220
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes221
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes222
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes223
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 55 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `55` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut55`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks55`: `SolveBallNodeChecks 55 i (solveBallPanelOut55 i)` for `i < 32`.
  `solveBallOut_panel55`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum55`, `solveBallPanelSumInt55`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum55`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 55` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `1760 ≤ n ≤ 1791`, of the node modules
`BallNodes220.lean` to `BallNodes223.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `55`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut55 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut1760, solveBallNodeOut1761, solveBallNodeOut1762, solveBallNodeOut1763,
    solveBallNodeOut1764, solveBallNodeOut1765, solveBallNodeOut1766, solveBallNodeOut1767,
    solveBallNodeOut1768, solveBallNodeOut1769, solveBallNodeOut1770, solveBallNodeOut1771,
    solveBallNodeOut1772, solveBallNodeOut1773, solveBallNodeOut1774, solveBallNodeOut1775,
    solveBallNodeOut1776, solveBallNodeOut1777, solveBallNodeOut1778, solveBallNodeOut1779,
    solveBallNodeOut1780, solveBallNodeOut1781, solveBallNodeOut1782, solveBallNodeOut1783,
    solveBallNodeOut1784, solveBallNodeOut1785, solveBallNodeOut1786, solveBallNodeOut1787,
    solveBallNodeOut1788, solveBallNodeOut1789, solveBallNodeOut1790, solveBallNodeOut1791] i 0

/-- **Every node of the panel `55` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks55 :
    ∀ i < 32, SolveBallNodeChecks 55 i (solveBallPanelOut55 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1760 solveBallOutputCheck_node1760,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1761 solveBallOutputCheck_node1761,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1762 solveBallOutputCheck_node1762,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1763 solveBallOutputCheck_node1763,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1764 solveBallOutputCheck_node1764,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1765 solveBallOutputCheck_node1765,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1766 solveBallOutputCheck_node1766,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1767 solveBallOutputCheck_node1767,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1768 solveBallOutputCheck_node1768,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1769 solveBallOutputCheck_node1769,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1770 solveBallOutputCheck_node1770,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1771 solveBallOutputCheck_node1771,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1772 solveBallOutputCheck_node1772,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1773 solveBallOutputCheck_node1773,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1774 solveBallOutputCheck_node1774,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1775 solveBallOutputCheck_node1775,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1776 solveBallOutputCheck_node1776,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1777 solveBallOutputCheck_node1777,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1778 solveBallOutputCheck_node1778,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1779 solveBallOutputCheck_node1779,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1780 solveBallOutputCheck_node1780,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1781 solveBallOutputCheck_node1781,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1782 solveBallOutputCheck_node1782,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1783 solveBallOutputCheck_node1783,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1784 solveBallOutputCheck_node1784,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1785 solveBallOutputCheck_node1785,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1786 solveBallOutputCheck_node1786,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1787 solveBallOutputCheck_node1787,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1788 solveBallOutputCheck_node1788,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1789 solveBallOutputCheck_node1789,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1790 solveBallOutputCheck_node1790,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1791 solveBallOutputCheck_node1791]

/-- The outputs of the block of the solve at the `32` nodes of the panel `55`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel55 : ∀ i < 32, solveBallOut 55 i = solveBallPanelOut55 i :=
  fun i hi ↦ (solveBallPanelChecks55 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `55`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum55 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 55 solveBallPanelOut55)

/-- The literal of the panel `55` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt55 : (solveBallPanelSum55 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 55 solveBallPanelOut55 := by
  cega

/-- **The sum of the rule on the panel `55`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 55` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum55 : (solveBallPanelSum55 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 55 + zBias 256 930 :=
  solveBallPanelSumInt55.trans
    (panelPairSumInt_eq solvePanelScale 64 930 55 solveBallOut_panel55)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
