/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes88
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes89
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes90
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes91
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 22 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `22` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut22`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks22`: `SolveBallNodeChecks 22 i (solveBallPanelOut22 i)` for `i < 32`.
  `solveBallOut_panel22`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum22`, `solveBallPanelSumInt22`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum22`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 22` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `704 ≤ n ≤ 735`, of the node modules
`BallNodes88.lean` to `BallNodes91.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `22`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut22 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut704, solveBallNodeOut705, solveBallNodeOut706, solveBallNodeOut707,
    solveBallNodeOut708, solveBallNodeOut709, solveBallNodeOut710, solveBallNodeOut711,
    solveBallNodeOut712, solveBallNodeOut713, solveBallNodeOut714, solveBallNodeOut715,
    solveBallNodeOut716, solveBallNodeOut717, solveBallNodeOut718, solveBallNodeOut719,
    solveBallNodeOut720, solveBallNodeOut721, solveBallNodeOut722, solveBallNodeOut723,
    solveBallNodeOut724, solveBallNodeOut725, solveBallNodeOut726, solveBallNodeOut727,
    solveBallNodeOut728, solveBallNodeOut729, solveBallNodeOut730, solveBallNodeOut731,
    solveBallNodeOut732, solveBallNodeOut733, solveBallNodeOut734, solveBallNodeOut735] i 0

/-- **Every node of the panel `22` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks22 :
    ∀ i < 32, SolveBallNodeChecks 22 i (solveBallPanelOut22 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node704 solveBallOutputCheck_node704,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node705 solveBallOutputCheck_node705,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node706 solveBallOutputCheck_node706,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node707 solveBallOutputCheck_node707,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node708 solveBallOutputCheck_node708,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node709 solveBallOutputCheck_node709,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node710 solveBallOutputCheck_node710,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node711 solveBallOutputCheck_node711,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node712 solveBallOutputCheck_node712,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node713 solveBallOutputCheck_node713,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node714 solveBallOutputCheck_node714,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node715 solveBallOutputCheck_node715,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node716 solveBallOutputCheck_node716,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node717 solveBallOutputCheck_node717,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node718 solveBallOutputCheck_node718,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node719 solveBallOutputCheck_node719,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node720 solveBallOutputCheck_node720,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node721 solveBallOutputCheck_node721,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node722 solveBallOutputCheck_node722,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node723 solveBallOutputCheck_node723,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node724 solveBallOutputCheck_node724,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node725 solveBallOutputCheck_node725,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node726 solveBallOutputCheck_node726,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node727 solveBallOutputCheck_node727,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node728 solveBallOutputCheck_node728,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node729 solveBallOutputCheck_node729,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node730 solveBallOutputCheck_node730,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node731 solveBallOutputCheck_node731,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node732 solveBallOutputCheck_node732,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node733 solveBallOutputCheck_node733,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node734 solveBallOutputCheck_node734,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node735 solveBallOutputCheck_node735]

/-- The outputs of the block of the solve at the `32` nodes of the panel `22`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel22 : ∀ i < 32, solveBallOut 22 i = solveBallPanelOut22 i :=
  fun i hi ↦ (solveBallPanelChecks22 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `22`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum22 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 22 solveBallPanelOut22)

/-- The literal of the panel `22` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt22 : (solveBallPanelSum22 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 22 solveBallPanelOut22 := by
  cega

/-- **The sum of the rule on the panel `22`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 22` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum22 : (solveBallPanelSum22 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 22 + zBias 256 930 :=
  solveBallPanelSumInt22.trans
    (panelPairSumInt_eq solvePanelScale 64 930 22 solveBallOut_panel22)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
