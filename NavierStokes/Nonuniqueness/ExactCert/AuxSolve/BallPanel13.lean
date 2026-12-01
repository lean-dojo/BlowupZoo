/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes52
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes53
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes54
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes55
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 13 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `13` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut13`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks13`: `SolveBallNodeChecks 13 i (solveBallPanelOut13 i)` for `i < 32`.
  `solveBallOut_panel13`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum13`, `solveBallPanelSumInt13`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum13`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 13` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `416 ≤ n ≤ 447`, of the node modules
`BallNodes52.lean` to `BallNodes55.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `13`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut13 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut416, solveBallNodeOut417, solveBallNodeOut418, solveBallNodeOut419,
    solveBallNodeOut420, solveBallNodeOut421, solveBallNodeOut422, solveBallNodeOut423,
    solveBallNodeOut424, solveBallNodeOut425, solveBallNodeOut426, solveBallNodeOut427,
    solveBallNodeOut428, solveBallNodeOut429, solveBallNodeOut430, solveBallNodeOut431,
    solveBallNodeOut432, solveBallNodeOut433, solveBallNodeOut434, solveBallNodeOut435,
    solveBallNodeOut436, solveBallNodeOut437, solveBallNodeOut438, solveBallNodeOut439,
    solveBallNodeOut440, solveBallNodeOut441, solveBallNodeOut442, solveBallNodeOut443,
    solveBallNodeOut444, solveBallNodeOut445, solveBallNodeOut446, solveBallNodeOut447] i 0

/-- **Every node of the panel `13` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks13 :
    ∀ i < 32, SolveBallNodeChecks 13 i (solveBallPanelOut13 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node416 solveBallOutputCheck_node416,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node417 solveBallOutputCheck_node417,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node418 solveBallOutputCheck_node418,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node419 solveBallOutputCheck_node419,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node420 solveBallOutputCheck_node420,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node421 solveBallOutputCheck_node421,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node422 solveBallOutputCheck_node422,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node423 solveBallOutputCheck_node423,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node424 solveBallOutputCheck_node424,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node425 solveBallOutputCheck_node425,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node426 solveBallOutputCheck_node426,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node427 solveBallOutputCheck_node427,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node428 solveBallOutputCheck_node428,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node429 solveBallOutputCheck_node429,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node430 solveBallOutputCheck_node430,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node431 solveBallOutputCheck_node431,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node432 solveBallOutputCheck_node432,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node433 solveBallOutputCheck_node433,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node434 solveBallOutputCheck_node434,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node435 solveBallOutputCheck_node435,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node436 solveBallOutputCheck_node436,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node437 solveBallOutputCheck_node437,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node438 solveBallOutputCheck_node438,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node439 solveBallOutputCheck_node439,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node440 solveBallOutputCheck_node440,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node441 solveBallOutputCheck_node441,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node442 solveBallOutputCheck_node442,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node443 solveBallOutputCheck_node443,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node444 solveBallOutputCheck_node444,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node445 solveBallOutputCheck_node445,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node446 solveBallOutputCheck_node446,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node447 solveBallOutputCheck_node447]

/-- The outputs of the block of the solve at the `32` nodes of the panel `13`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel13 : ∀ i < 32, solveBallOut 13 i = solveBallPanelOut13 i :=
  fun i hi ↦ (solveBallPanelChecks13 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `13`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum13 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 13 solveBallPanelOut13)

/-- The literal of the panel `13` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt13 : (solveBallPanelSum13 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 13 solveBallPanelOut13 := by
  cega

/-- **The sum of the rule on the panel `13`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 13` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum13 : (solveBallPanelSum13 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 13 + zBias 256 930 :=
  solveBallPanelSumInt13.trans
    (panelPairSumInt_eq solvePanelScale 64 930 13 solveBallOut_panel13)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
