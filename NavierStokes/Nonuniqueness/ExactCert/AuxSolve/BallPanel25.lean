/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes100
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes101
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes102
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes103
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 25 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `25` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut25`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks25`: `SolveBallNodeChecks 25 i (solveBallPanelOut25 i)` for `i < 32`.
  `solveBallOut_panel25`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum25`, `solveBallPanelSumInt25`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum25`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 25` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `800 ≤ n ≤ 831`, of the node modules
`BallNodes100.lean` to `BallNodes103.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `25`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut25 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut800, solveBallNodeOut801, solveBallNodeOut802, solveBallNodeOut803,
    solveBallNodeOut804, solveBallNodeOut805, solveBallNodeOut806, solveBallNodeOut807,
    solveBallNodeOut808, solveBallNodeOut809, solveBallNodeOut810, solveBallNodeOut811,
    solveBallNodeOut812, solveBallNodeOut813, solveBallNodeOut814, solveBallNodeOut815,
    solveBallNodeOut816, solveBallNodeOut817, solveBallNodeOut818, solveBallNodeOut819,
    solveBallNodeOut820, solveBallNodeOut821, solveBallNodeOut822, solveBallNodeOut823,
    solveBallNodeOut824, solveBallNodeOut825, solveBallNodeOut826, solveBallNodeOut827,
    solveBallNodeOut828, solveBallNodeOut829, solveBallNodeOut830, solveBallNodeOut831] i 0

/-- **Every node of the panel `25` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks25 :
    ∀ i < 32, SolveBallNodeChecks 25 i (solveBallPanelOut25 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node800 solveBallOutputCheck_node800,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node801 solveBallOutputCheck_node801,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node802 solveBallOutputCheck_node802,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node803 solveBallOutputCheck_node803,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node804 solveBallOutputCheck_node804,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node805 solveBallOutputCheck_node805,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node806 solveBallOutputCheck_node806,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node807 solveBallOutputCheck_node807,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node808 solveBallOutputCheck_node808,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node809 solveBallOutputCheck_node809,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node810 solveBallOutputCheck_node810,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node811 solveBallOutputCheck_node811,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node812 solveBallOutputCheck_node812,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node813 solveBallOutputCheck_node813,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node814 solveBallOutputCheck_node814,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node815 solveBallOutputCheck_node815,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node816 solveBallOutputCheck_node816,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node817 solveBallOutputCheck_node817,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node818 solveBallOutputCheck_node818,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node819 solveBallOutputCheck_node819,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node820 solveBallOutputCheck_node820,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node821 solveBallOutputCheck_node821,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node822 solveBallOutputCheck_node822,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node823 solveBallOutputCheck_node823,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node824 solveBallOutputCheck_node824,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node825 solveBallOutputCheck_node825,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node826 solveBallOutputCheck_node826,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node827 solveBallOutputCheck_node827,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node828 solveBallOutputCheck_node828,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node829 solveBallOutputCheck_node829,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node830 solveBallOutputCheck_node830,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node831 solveBallOutputCheck_node831]

/-- The outputs of the block of the solve at the `32` nodes of the panel `25`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel25 : ∀ i < 32, solveBallOut 25 i = solveBallPanelOut25 i :=
  fun i hi ↦ (solveBallPanelChecks25 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `25`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum25 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 25 solveBallPanelOut25)

/-- The literal of the panel `25` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt25 : (solveBallPanelSum25 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 25 solveBallPanelOut25 := by
  cega

/-- **The sum of the rule on the panel `25`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 25` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum25 : (solveBallPanelSum25 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 25 + zBias 256 930 :=
  solveBallPanelSumInt25.trans
    (panelPairSumInt_eq solvePanelScale 64 930 25 solveBallOut_panel25)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
