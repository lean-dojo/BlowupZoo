/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes224
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes225
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes226
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes227
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 56 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `56` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut56`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks56`: `SolveBallNodeChecks 56 i (solveBallPanelOut56 i)` for `i < 32`.
  `solveBallOut_panel56`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum56`, `solveBallPanelSumInt56`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum56`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 56` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `1792 ≤ n ≤ 1823`, of the node modules
`BallNodes224.lean` to `BallNodes227.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `56`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut56 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut1792, solveBallNodeOut1793, solveBallNodeOut1794, solveBallNodeOut1795,
    solveBallNodeOut1796, solveBallNodeOut1797, solveBallNodeOut1798, solveBallNodeOut1799,
    solveBallNodeOut1800, solveBallNodeOut1801, solveBallNodeOut1802, solveBallNodeOut1803,
    solveBallNodeOut1804, solveBallNodeOut1805, solveBallNodeOut1806, solveBallNodeOut1807,
    solveBallNodeOut1808, solveBallNodeOut1809, solveBallNodeOut1810, solveBallNodeOut1811,
    solveBallNodeOut1812, solveBallNodeOut1813, solveBallNodeOut1814, solveBallNodeOut1815,
    solveBallNodeOut1816, solveBallNodeOut1817, solveBallNodeOut1818, solveBallNodeOut1819,
    solveBallNodeOut1820, solveBallNodeOut1821, solveBallNodeOut1822, solveBallNodeOut1823] i 0

/-- **Every node of the panel `56` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks56 :
    ∀ i < 32, SolveBallNodeChecks 56 i (solveBallPanelOut56 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1792 solveBallOutputCheck_node1792,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1793 solveBallOutputCheck_node1793,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1794 solveBallOutputCheck_node1794,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1795 solveBallOutputCheck_node1795,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1796 solveBallOutputCheck_node1796,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1797 solveBallOutputCheck_node1797,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1798 solveBallOutputCheck_node1798,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1799 solveBallOutputCheck_node1799,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1800 solveBallOutputCheck_node1800,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1801 solveBallOutputCheck_node1801,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1802 solveBallOutputCheck_node1802,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1803 solveBallOutputCheck_node1803,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1804 solveBallOutputCheck_node1804,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1805 solveBallOutputCheck_node1805,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1806 solveBallOutputCheck_node1806,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1807 solveBallOutputCheck_node1807,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1808 solveBallOutputCheck_node1808,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1809 solveBallOutputCheck_node1809,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1810 solveBallOutputCheck_node1810,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1811 solveBallOutputCheck_node1811,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1812 solveBallOutputCheck_node1812,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1813 solveBallOutputCheck_node1813,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1814 solveBallOutputCheck_node1814,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1815 solveBallOutputCheck_node1815,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1816 solveBallOutputCheck_node1816,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1817 solveBallOutputCheck_node1817,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1818 solveBallOutputCheck_node1818,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1819 solveBallOutputCheck_node1819,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1820 solveBallOutputCheck_node1820,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1821 solveBallOutputCheck_node1821,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1822 solveBallOutputCheck_node1822,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1823 solveBallOutputCheck_node1823]

/-- The outputs of the block of the solve at the `32` nodes of the panel `56`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel56 : ∀ i < 32, solveBallOut 56 i = solveBallPanelOut56 i :=
  fun i hi ↦ (solveBallPanelChecks56 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `56`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum56 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 56 solveBallPanelOut56)

/-- The literal of the panel `56` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt56 : (solveBallPanelSum56 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 56 solveBallPanelOut56 := by
  cega

/-- **The sum of the rule on the panel `56`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 56` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum56 : (solveBallPanelSum56 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 56 + zBias 256 930 :=
  solveBallPanelSumInt56.trans
    (panelPairSumInt_eq solvePanelScale 64 930 56 solveBallOut_panel56)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
