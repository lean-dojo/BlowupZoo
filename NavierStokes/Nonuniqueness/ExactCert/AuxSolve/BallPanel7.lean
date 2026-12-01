/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes28
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes29
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes30
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes31
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 7 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `7` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut7`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks7`: `SolveBallNodeChecks 7 i (solveBallPanelOut7 i)` for `i < 32`.
  `solveBallOut_panel7`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum7`, `solveBallPanelSumInt7`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum7`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 7` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `224 ≤ n ≤ 255`, of the node modules
`BallNodes28.lean` to `BallNodes31.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `7`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut7 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut224, solveBallNodeOut225, solveBallNodeOut226, solveBallNodeOut227,
    solveBallNodeOut228, solveBallNodeOut229, solveBallNodeOut230, solveBallNodeOut231,
    solveBallNodeOut232, solveBallNodeOut233, solveBallNodeOut234, solveBallNodeOut235,
    solveBallNodeOut236, solveBallNodeOut237, solveBallNodeOut238, solveBallNodeOut239,
    solveBallNodeOut240, solveBallNodeOut241, solveBallNodeOut242, solveBallNodeOut243,
    solveBallNodeOut244, solveBallNodeOut245, solveBallNodeOut246, solveBallNodeOut247,
    solveBallNodeOut248, solveBallNodeOut249, solveBallNodeOut250, solveBallNodeOut251,
    solveBallNodeOut252, solveBallNodeOut253, solveBallNodeOut254, solveBallNodeOut255] i 0

/-- **Every node of the panel `7` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks7 :
    ∀ i < 32, SolveBallNodeChecks 7 i (solveBallPanelOut7 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node224 solveBallOutputCheck_node224,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node225 solveBallOutputCheck_node225,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node226 solveBallOutputCheck_node226,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node227 solveBallOutputCheck_node227,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node228 solveBallOutputCheck_node228,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node229 solveBallOutputCheck_node229,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node230 solveBallOutputCheck_node230,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node231 solveBallOutputCheck_node231,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node232 solveBallOutputCheck_node232,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node233 solveBallOutputCheck_node233,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node234 solveBallOutputCheck_node234,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node235 solveBallOutputCheck_node235,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node236 solveBallOutputCheck_node236,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node237 solveBallOutputCheck_node237,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node238 solveBallOutputCheck_node238,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node239 solveBallOutputCheck_node239,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node240 solveBallOutputCheck_node240,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node241 solveBallOutputCheck_node241,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node242 solveBallOutputCheck_node242,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node243 solveBallOutputCheck_node243,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node244 solveBallOutputCheck_node244,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node245 solveBallOutputCheck_node245,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node246 solveBallOutputCheck_node246,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node247 solveBallOutputCheck_node247,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node248 solveBallOutputCheck_node248,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node249 solveBallOutputCheck_node249,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node250 solveBallOutputCheck_node250,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node251 solveBallOutputCheck_node251,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node252 solveBallOutputCheck_node252,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node253 solveBallOutputCheck_node253,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node254 solveBallOutputCheck_node254,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node255 solveBallOutputCheck_node255]

/-- The outputs of the block of the solve at the `32` nodes of the panel `7`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel7 : ∀ i < 32, solveBallOut 7 i = solveBallPanelOut7 i :=
  fun i hi ↦ (solveBallPanelChecks7 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `7`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum7 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 7 solveBallPanelOut7)

/-- The literal of the panel `7` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt7 : (solveBallPanelSum7 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 7 solveBallPanelOut7 := by
  cega

/-- **The sum of the rule on the panel `7`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 7` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum7 : (solveBallPanelSum7 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 7 + zBias 256 930 :=
  solveBallPanelSumInt7.trans
    (panelPairSumInt_eq solvePanelScale 64 930 7 solveBallOut_panel7)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
