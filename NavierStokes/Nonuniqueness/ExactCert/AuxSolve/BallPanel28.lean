/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes112
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes113
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes114
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes115
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 28 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `28` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut28`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks28`: `SolveBallNodeChecks 28 i (solveBallPanelOut28 i)` for `i < 32`.
  `solveBallOut_panel28`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum28`, `solveBallPanelSumInt28`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum28`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 28` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `896 ≤ n ≤ 927`, of the node modules
`BallNodes112.lean` to `BallNodes115.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `28`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut28 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut896, solveBallNodeOut897, solveBallNodeOut898, solveBallNodeOut899,
    solveBallNodeOut900, solveBallNodeOut901, solveBallNodeOut902, solveBallNodeOut903,
    solveBallNodeOut904, solveBallNodeOut905, solveBallNodeOut906, solveBallNodeOut907,
    solveBallNodeOut908, solveBallNodeOut909, solveBallNodeOut910, solveBallNodeOut911,
    solveBallNodeOut912, solveBallNodeOut913, solveBallNodeOut914, solveBallNodeOut915,
    solveBallNodeOut916, solveBallNodeOut917, solveBallNodeOut918, solveBallNodeOut919,
    solveBallNodeOut920, solveBallNodeOut921, solveBallNodeOut922, solveBallNodeOut923,
    solveBallNodeOut924, solveBallNodeOut925, solveBallNodeOut926, solveBallNodeOut927] i 0

/-- **Every node of the panel `28` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks28 :
    ∀ i < 32, SolveBallNodeChecks 28 i (solveBallPanelOut28 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node896 solveBallOutputCheck_node896,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node897 solveBallOutputCheck_node897,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node898 solveBallOutputCheck_node898,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node899 solveBallOutputCheck_node899,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node900 solveBallOutputCheck_node900,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node901 solveBallOutputCheck_node901,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node902 solveBallOutputCheck_node902,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node903 solveBallOutputCheck_node903,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node904 solveBallOutputCheck_node904,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node905 solveBallOutputCheck_node905,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node906 solveBallOutputCheck_node906,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node907 solveBallOutputCheck_node907,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node908 solveBallOutputCheck_node908,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node909 solveBallOutputCheck_node909,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node910 solveBallOutputCheck_node910,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node911 solveBallOutputCheck_node911,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node912 solveBallOutputCheck_node912,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node913 solveBallOutputCheck_node913,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node914 solveBallOutputCheck_node914,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node915 solveBallOutputCheck_node915,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node916 solveBallOutputCheck_node916,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node917 solveBallOutputCheck_node917,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node918 solveBallOutputCheck_node918,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node919 solveBallOutputCheck_node919,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node920 solveBallOutputCheck_node920,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node921 solveBallOutputCheck_node921,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node922 solveBallOutputCheck_node922,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node923 solveBallOutputCheck_node923,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node924 solveBallOutputCheck_node924,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node925 solveBallOutputCheck_node925,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node926 solveBallOutputCheck_node926,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node927 solveBallOutputCheck_node927]

/-- The outputs of the block of the solve at the `32` nodes of the panel `28`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel28 : ∀ i < 32, solveBallOut 28 i = solveBallPanelOut28 i :=
  fun i hi ↦ (solveBallPanelChecks28 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `28`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum28 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 28 solveBallPanelOut28)

/-- The literal of the panel `28` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt28 : (solveBallPanelSum28 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 28 solveBallPanelOut28 := by
  cega

/-- **The sum of the rule on the panel `28`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 28` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum28 : (solveBallPanelSum28 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 28 + zBias 256 930 :=
  solveBallPanelSumInt28.trans
    (panelPairSumInt_eq solvePanelScale 64 930 28 solveBallOut_panel28)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
