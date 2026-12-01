/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes20
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes21
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes22
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes23
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 5 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `5` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut5`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks5`: `SolveBallNodeChecks 5 i (solveBallPanelOut5 i)` for `i < 32`.
  `solveBallOut_panel5`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum5`, `solveBallPanelSumInt5`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum5`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 5` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `160 ≤ n ≤ 191`, of the node modules
`BallNodes20.lean` to `BallNodes23.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `5`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut5 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut160, solveBallNodeOut161, solveBallNodeOut162, solveBallNodeOut163,
    solveBallNodeOut164, solveBallNodeOut165, solveBallNodeOut166, solveBallNodeOut167,
    solveBallNodeOut168, solveBallNodeOut169, solveBallNodeOut170, solveBallNodeOut171,
    solveBallNodeOut172, solveBallNodeOut173, solveBallNodeOut174, solveBallNodeOut175,
    solveBallNodeOut176, solveBallNodeOut177, solveBallNodeOut178, solveBallNodeOut179,
    solveBallNodeOut180, solveBallNodeOut181, solveBallNodeOut182, solveBallNodeOut183,
    solveBallNodeOut184, solveBallNodeOut185, solveBallNodeOut186, solveBallNodeOut187,
    solveBallNodeOut188, solveBallNodeOut189, solveBallNodeOut190, solveBallNodeOut191] i 0

/-- **Every node of the panel `5` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks5 :
    ∀ i < 32, SolveBallNodeChecks 5 i (solveBallPanelOut5 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node160 solveBallOutputCheck_node160,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node161 solveBallOutputCheck_node161,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node162 solveBallOutputCheck_node162,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node163 solveBallOutputCheck_node163,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node164 solveBallOutputCheck_node164,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node165 solveBallOutputCheck_node165,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node166 solveBallOutputCheck_node166,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node167 solveBallOutputCheck_node167,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node168 solveBallOutputCheck_node168,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node169 solveBallOutputCheck_node169,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node170 solveBallOutputCheck_node170,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node171 solveBallOutputCheck_node171,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node172 solveBallOutputCheck_node172,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node173 solveBallOutputCheck_node173,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node174 solveBallOutputCheck_node174,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node175 solveBallOutputCheck_node175,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node176 solveBallOutputCheck_node176,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node177 solveBallOutputCheck_node177,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node178 solveBallOutputCheck_node178,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node179 solveBallOutputCheck_node179,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node180 solveBallOutputCheck_node180,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node181 solveBallOutputCheck_node181,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node182 solveBallOutputCheck_node182,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node183 solveBallOutputCheck_node183,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node184 solveBallOutputCheck_node184,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node185 solveBallOutputCheck_node185,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node186 solveBallOutputCheck_node186,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node187 solveBallOutputCheck_node187,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node188 solveBallOutputCheck_node188,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node189 solveBallOutputCheck_node189,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node190 solveBallOutputCheck_node190,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node191 solveBallOutputCheck_node191]

/-- The outputs of the block of the solve at the `32` nodes of the panel `5`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel5 : ∀ i < 32, solveBallOut 5 i = solveBallPanelOut5 i :=
  fun i hi ↦ (solveBallPanelChecks5 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `5`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum5 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 5 solveBallPanelOut5)

/-- The literal of the panel `5` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt5 : (solveBallPanelSum5 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 5 solveBallPanelOut5 := by
  cega

/-- **The sum of the rule on the panel `5`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 5` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum5 : (solveBallPanelSum5 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 5 + zBias 256 930 :=
  solveBallPanelSumInt5.trans
    (panelPairSumInt_eq solvePanelScale 64 930 5 solveBallOut_panel5)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
