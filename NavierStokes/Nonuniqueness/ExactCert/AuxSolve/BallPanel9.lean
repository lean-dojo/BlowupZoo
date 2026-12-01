/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes36
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes37
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes38
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes39
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 9 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `9` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut9`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks9`: `SolveBallNodeChecks 9 i (solveBallPanelOut9 i)` for `i < 32`.
  `solveBallOut_panel9`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum9`, `solveBallPanelSumInt9`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum9`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 9` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `288 ≤ n ≤ 319`, of the node modules
`BallNodes36.lean` to `BallNodes39.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `9`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut9 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut288, solveBallNodeOut289, solveBallNodeOut290, solveBallNodeOut291,
    solveBallNodeOut292, solveBallNodeOut293, solveBallNodeOut294, solveBallNodeOut295,
    solveBallNodeOut296, solveBallNodeOut297, solveBallNodeOut298, solveBallNodeOut299,
    solveBallNodeOut300, solveBallNodeOut301, solveBallNodeOut302, solveBallNodeOut303,
    solveBallNodeOut304, solveBallNodeOut305, solveBallNodeOut306, solveBallNodeOut307,
    solveBallNodeOut308, solveBallNodeOut309, solveBallNodeOut310, solveBallNodeOut311,
    solveBallNodeOut312, solveBallNodeOut313, solveBallNodeOut314, solveBallNodeOut315,
    solveBallNodeOut316, solveBallNodeOut317, solveBallNodeOut318, solveBallNodeOut319] i 0

/-- **Every node of the panel `9` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks9 :
    ∀ i < 32, SolveBallNodeChecks 9 i (solveBallPanelOut9 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node288 solveBallOutputCheck_node288,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node289 solveBallOutputCheck_node289,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node290 solveBallOutputCheck_node290,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node291 solveBallOutputCheck_node291,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node292 solveBallOutputCheck_node292,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node293 solveBallOutputCheck_node293,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node294 solveBallOutputCheck_node294,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node295 solveBallOutputCheck_node295,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node296 solveBallOutputCheck_node296,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node297 solveBallOutputCheck_node297,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node298 solveBallOutputCheck_node298,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node299 solveBallOutputCheck_node299,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node300 solveBallOutputCheck_node300,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node301 solveBallOutputCheck_node301,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node302 solveBallOutputCheck_node302,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node303 solveBallOutputCheck_node303,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node304 solveBallOutputCheck_node304,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node305 solveBallOutputCheck_node305,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node306 solveBallOutputCheck_node306,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node307 solveBallOutputCheck_node307,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node308 solveBallOutputCheck_node308,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node309 solveBallOutputCheck_node309,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node310 solveBallOutputCheck_node310,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node311 solveBallOutputCheck_node311,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node312 solveBallOutputCheck_node312,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node313 solveBallOutputCheck_node313,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node314 solveBallOutputCheck_node314,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node315 solveBallOutputCheck_node315,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node316 solveBallOutputCheck_node316,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node317 solveBallOutputCheck_node317,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node318 solveBallOutputCheck_node318,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node319 solveBallOutputCheck_node319]

/-- The outputs of the block of the solve at the `32` nodes of the panel `9`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel9 : ∀ i < 32, solveBallOut 9 i = solveBallPanelOut9 i :=
  fun i hi ↦ (solveBallPanelChecks9 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `9`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum9 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 9 solveBallPanelOut9)

/-- The literal of the panel `9` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt9 : (solveBallPanelSum9 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 9 solveBallPanelOut9 := by
  cega

/-- **The sum of the rule on the panel `9`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 9` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum9 : (solveBallPanelSum9 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 9 + zBias 256 930 :=
  solveBallPanelSumInt9.trans
    (panelPairSumInt_eq solvePanelScale 64 930 9 solveBallOut_panel9)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
