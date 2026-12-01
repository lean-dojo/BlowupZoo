/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes24
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes25
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes26
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes27
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 6 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `6` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut6`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks6`: `SolveBallNodeChecks 6 i (solveBallPanelOut6 i)` for `i < 32`.
  `solveBallOut_panel6`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum6`, `solveBallPanelSumInt6`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum6`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 6` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `192 ≤ n ≤ 223`, of the node modules
`BallNodes24.lean` to `BallNodes27.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `6`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut6 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut192, solveBallNodeOut193, solveBallNodeOut194, solveBallNodeOut195,
    solveBallNodeOut196, solveBallNodeOut197, solveBallNodeOut198, solveBallNodeOut199,
    solveBallNodeOut200, solveBallNodeOut201, solveBallNodeOut202, solveBallNodeOut203,
    solveBallNodeOut204, solveBallNodeOut205, solveBallNodeOut206, solveBallNodeOut207,
    solveBallNodeOut208, solveBallNodeOut209, solveBallNodeOut210, solveBallNodeOut211,
    solveBallNodeOut212, solveBallNodeOut213, solveBallNodeOut214, solveBallNodeOut215,
    solveBallNodeOut216, solveBallNodeOut217, solveBallNodeOut218, solveBallNodeOut219,
    solveBallNodeOut220, solveBallNodeOut221, solveBallNodeOut222, solveBallNodeOut223] i 0

/-- **Every node of the panel `6` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks6 :
    ∀ i < 32, SolveBallNodeChecks 6 i (solveBallPanelOut6 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node192 solveBallOutputCheck_node192,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node193 solveBallOutputCheck_node193,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node194 solveBallOutputCheck_node194,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node195 solveBallOutputCheck_node195,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node196 solveBallOutputCheck_node196,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node197 solveBallOutputCheck_node197,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node198 solveBallOutputCheck_node198,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node199 solveBallOutputCheck_node199,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node200 solveBallOutputCheck_node200,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node201 solveBallOutputCheck_node201,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node202 solveBallOutputCheck_node202,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node203 solveBallOutputCheck_node203,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node204 solveBallOutputCheck_node204,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node205 solveBallOutputCheck_node205,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node206 solveBallOutputCheck_node206,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node207 solveBallOutputCheck_node207,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node208 solveBallOutputCheck_node208,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node209 solveBallOutputCheck_node209,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node210 solveBallOutputCheck_node210,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node211 solveBallOutputCheck_node211,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node212 solveBallOutputCheck_node212,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node213 solveBallOutputCheck_node213,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node214 solveBallOutputCheck_node214,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node215 solveBallOutputCheck_node215,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node216 solveBallOutputCheck_node216,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node217 solveBallOutputCheck_node217,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node218 solveBallOutputCheck_node218,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node219 solveBallOutputCheck_node219,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node220 solveBallOutputCheck_node220,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node221 solveBallOutputCheck_node221,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node222 solveBallOutputCheck_node222,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node223 solveBallOutputCheck_node223]

/-- The outputs of the block of the solve at the `32` nodes of the panel `6`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel6 : ∀ i < 32, solveBallOut 6 i = solveBallPanelOut6 i :=
  fun i hi ↦ (solveBallPanelChecks6 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `6`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum6 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 6 solveBallPanelOut6)

/-- The literal of the panel `6` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt6 : (solveBallPanelSum6 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 6 solveBallPanelOut6 := by
  cega

/-- **The sum of the rule on the panel `6`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 6` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum6 : (solveBallPanelSum6 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 6 + zBias 256 930 :=
  solveBallPanelSumInt6.trans
    (panelPairSumInt_eq solvePanelScale 64 930 6 solveBallOut_panel6)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
