/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes44
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes45
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes46
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes47
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 11 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `11` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut11`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks11`: `SolveBallNodeChecks 11 i (solveBallPanelOut11 i)` for `i < 32`.
  `solveBallOut_panel11`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum11`, `solveBallPanelSumInt11`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum11`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 11` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `352 ≤ n ≤ 383`, of the node modules
`BallNodes44.lean` to `BallNodes47.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `11`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut11 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut352, solveBallNodeOut353, solveBallNodeOut354, solveBallNodeOut355,
    solveBallNodeOut356, solveBallNodeOut357, solveBallNodeOut358, solveBallNodeOut359,
    solveBallNodeOut360, solveBallNodeOut361, solveBallNodeOut362, solveBallNodeOut363,
    solveBallNodeOut364, solveBallNodeOut365, solveBallNodeOut366, solveBallNodeOut367,
    solveBallNodeOut368, solveBallNodeOut369, solveBallNodeOut370, solveBallNodeOut371,
    solveBallNodeOut372, solveBallNodeOut373, solveBallNodeOut374, solveBallNodeOut375,
    solveBallNodeOut376, solveBallNodeOut377, solveBallNodeOut378, solveBallNodeOut379,
    solveBallNodeOut380, solveBallNodeOut381, solveBallNodeOut382, solveBallNodeOut383] i 0

/-- **Every node of the panel `11` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks11 :
    ∀ i < 32, SolveBallNodeChecks 11 i (solveBallPanelOut11 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node352 solveBallOutputCheck_node352,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node353 solveBallOutputCheck_node353,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node354 solveBallOutputCheck_node354,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node355 solveBallOutputCheck_node355,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node356 solveBallOutputCheck_node356,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node357 solveBallOutputCheck_node357,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node358 solveBallOutputCheck_node358,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node359 solveBallOutputCheck_node359,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node360 solveBallOutputCheck_node360,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node361 solveBallOutputCheck_node361,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node362 solveBallOutputCheck_node362,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node363 solveBallOutputCheck_node363,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node364 solveBallOutputCheck_node364,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node365 solveBallOutputCheck_node365,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node366 solveBallOutputCheck_node366,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node367 solveBallOutputCheck_node367,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node368 solveBallOutputCheck_node368,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node369 solveBallOutputCheck_node369,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node370 solveBallOutputCheck_node370,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node371 solveBallOutputCheck_node371,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node372 solveBallOutputCheck_node372,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node373 solveBallOutputCheck_node373,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node374 solveBallOutputCheck_node374,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node375 solveBallOutputCheck_node375,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node376 solveBallOutputCheck_node376,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node377 solveBallOutputCheck_node377,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node378 solveBallOutputCheck_node378,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node379 solveBallOutputCheck_node379,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node380 solveBallOutputCheck_node380,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node381 solveBallOutputCheck_node381,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node382 solveBallOutputCheck_node382,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node383 solveBallOutputCheck_node383]

/-- The outputs of the block of the solve at the `32` nodes of the panel `11`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel11 : ∀ i < 32, solveBallOut 11 i = solveBallPanelOut11 i :=
  fun i hi ↦ (solveBallPanelChecks11 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `11`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum11 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 11 solveBallPanelOut11)

/-- The literal of the panel `11` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt11 : (solveBallPanelSum11 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 11 solveBallPanelOut11 := by
  cega

/-- **The sum of the rule on the panel `11`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 11` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum11 : (solveBallPanelSum11 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 11 + zBias 256 930 :=
  solveBallPanelSumInt11.trans
    (panelPairSumInt_eq solvePanelScale 64 930 11 solveBallOut_panel11)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
