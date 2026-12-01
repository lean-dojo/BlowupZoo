/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes48
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes49
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes50
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes51
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 12 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `12` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut12`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks12`: `SolveBallNodeChecks 12 i (solveBallPanelOut12 i)` for `i < 32`.
  `solveBallOut_panel12`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum12`, `solveBallPanelSumInt12`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum12`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 12` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `384 ≤ n ≤ 415`, of the node modules
`BallNodes48.lean` to `BallNodes51.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `12`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut12 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut384, solveBallNodeOut385, solveBallNodeOut386, solveBallNodeOut387,
    solveBallNodeOut388, solveBallNodeOut389, solveBallNodeOut390, solveBallNodeOut391,
    solveBallNodeOut392, solveBallNodeOut393, solveBallNodeOut394, solveBallNodeOut395,
    solveBallNodeOut396, solveBallNodeOut397, solveBallNodeOut398, solveBallNodeOut399,
    solveBallNodeOut400, solveBallNodeOut401, solveBallNodeOut402, solveBallNodeOut403,
    solveBallNodeOut404, solveBallNodeOut405, solveBallNodeOut406, solveBallNodeOut407,
    solveBallNodeOut408, solveBallNodeOut409, solveBallNodeOut410, solveBallNodeOut411,
    solveBallNodeOut412, solveBallNodeOut413, solveBallNodeOut414, solveBallNodeOut415] i 0

/-- **Every node of the panel `12` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks12 :
    ∀ i < 32, SolveBallNodeChecks 12 i (solveBallPanelOut12 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node384 solveBallOutputCheck_node384,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node385 solveBallOutputCheck_node385,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node386 solveBallOutputCheck_node386,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node387 solveBallOutputCheck_node387,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node388 solveBallOutputCheck_node388,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node389 solveBallOutputCheck_node389,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node390 solveBallOutputCheck_node390,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node391 solveBallOutputCheck_node391,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node392 solveBallOutputCheck_node392,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node393 solveBallOutputCheck_node393,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node394 solveBallOutputCheck_node394,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node395 solveBallOutputCheck_node395,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node396 solveBallOutputCheck_node396,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node397 solveBallOutputCheck_node397,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node398 solveBallOutputCheck_node398,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node399 solveBallOutputCheck_node399,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node400 solveBallOutputCheck_node400,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node401 solveBallOutputCheck_node401,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node402 solveBallOutputCheck_node402,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node403 solveBallOutputCheck_node403,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node404 solveBallOutputCheck_node404,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node405 solveBallOutputCheck_node405,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node406 solveBallOutputCheck_node406,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node407 solveBallOutputCheck_node407,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node408 solveBallOutputCheck_node408,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node409 solveBallOutputCheck_node409,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node410 solveBallOutputCheck_node410,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node411 solveBallOutputCheck_node411,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node412 solveBallOutputCheck_node412,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node413 solveBallOutputCheck_node413,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node414 solveBallOutputCheck_node414,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node415 solveBallOutputCheck_node415]

/-- The outputs of the block of the solve at the `32` nodes of the panel `12`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel12 : ∀ i < 32, solveBallOut 12 i = solveBallPanelOut12 i :=
  fun i hi ↦ (solveBallPanelChecks12 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `12`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum12 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 12 solveBallPanelOut12)

/-- The literal of the panel `12` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt12 : (solveBallPanelSum12 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 12 solveBallPanelOut12 := by
  cega

/-- **The sum of the rule on the panel `12`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 12` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum12 : (solveBallPanelSum12 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 12 + zBias 256 930 :=
  solveBallPanelSumInt12.trans
    (panelPairSumInt_eq solvePanelScale 64 930 12 solveBallOut_panel12)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
