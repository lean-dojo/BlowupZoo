/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes40
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes41
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes42
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes43
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 10 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `10` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut10`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks10`: `SolveBallNodeChecks 10 i (solveBallPanelOut10 i)` for `i < 32`.
  `solveBallOut_panel10`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum10`, `solveBallPanelSumInt10`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum10`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 10` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `320 ≤ n ≤ 351`, of the node modules
`BallNodes40.lean` to `BallNodes43.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `10`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut10 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut320, solveBallNodeOut321, solveBallNodeOut322, solveBallNodeOut323,
    solveBallNodeOut324, solveBallNodeOut325, solveBallNodeOut326, solveBallNodeOut327,
    solveBallNodeOut328, solveBallNodeOut329, solveBallNodeOut330, solveBallNodeOut331,
    solveBallNodeOut332, solveBallNodeOut333, solveBallNodeOut334, solveBallNodeOut335,
    solveBallNodeOut336, solveBallNodeOut337, solveBallNodeOut338, solveBallNodeOut339,
    solveBallNodeOut340, solveBallNodeOut341, solveBallNodeOut342, solveBallNodeOut343,
    solveBallNodeOut344, solveBallNodeOut345, solveBallNodeOut346, solveBallNodeOut347,
    solveBallNodeOut348, solveBallNodeOut349, solveBallNodeOut350, solveBallNodeOut351] i 0

/-- **Every node of the panel `10` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks10 :
    ∀ i < 32, SolveBallNodeChecks 10 i (solveBallPanelOut10 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node320 solveBallOutputCheck_node320,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node321 solveBallOutputCheck_node321,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node322 solveBallOutputCheck_node322,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node323 solveBallOutputCheck_node323,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node324 solveBallOutputCheck_node324,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node325 solveBallOutputCheck_node325,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node326 solveBallOutputCheck_node326,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node327 solveBallOutputCheck_node327,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node328 solveBallOutputCheck_node328,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node329 solveBallOutputCheck_node329,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node330 solveBallOutputCheck_node330,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node331 solveBallOutputCheck_node331,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node332 solveBallOutputCheck_node332,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node333 solveBallOutputCheck_node333,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node334 solveBallOutputCheck_node334,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node335 solveBallOutputCheck_node335,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node336 solveBallOutputCheck_node336,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node337 solveBallOutputCheck_node337,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node338 solveBallOutputCheck_node338,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node339 solveBallOutputCheck_node339,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node340 solveBallOutputCheck_node340,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node341 solveBallOutputCheck_node341,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node342 solveBallOutputCheck_node342,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node343 solveBallOutputCheck_node343,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node344 solveBallOutputCheck_node344,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node345 solveBallOutputCheck_node345,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node346 solveBallOutputCheck_node346,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node347 solveBallOutputCheck_node347,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node348 solveBallOutputCheck_node348,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node349 solveBallOutputCheck_node349,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node350 solveBallOutputCheck_node350,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node351 solveBallOutputCheck_node351]

/-- The outputs of the block of the solve at the `32` nodes of the panel `10`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel10 : ∀ i < 32, solveBallOut 10 i = solveBallPanelOut10 i :=
  fun i hi ↦ (solveBallPanelChecks10 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `10`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum10 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 10 solveBallPanelOut10)

/-- The literal of the panel `10` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt10 : (solveBallPanelSum10 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 10 solveBallPanelOut10 := by
  cega

/-- **The sum of the rule on the panel `10`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 10` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum10 : (solveBallPanelSum10 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 10 + zBias 256 930 :=
  solveBallPanelSumInt10.trans
    (panelPairSumInt_eq solvePanelScale 64 930 10 solveBallOut_panel10)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
