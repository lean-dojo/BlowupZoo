/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes68
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes69
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes70
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes71
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 17 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `17` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut17`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks17`: `SolveBallNodeChecks 17 i (solveBallPanelOut17 i)` for `i < 32`.
  `solveBallOut_panel17`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum17`, `solveBallPanelSumInt17`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum17`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 17` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `544 ≤ n ≤ 575`, of the node modules
`BallNodes68.lean` to `BallNodes71.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `17`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut17 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut544, solveBallNodeOut545, solveBallNodeOut546, solveBallNodeOut547,
    solveBallNodeOut548, solveBallNodeOut549, solveBallNodeOut550, solveBallNodeOut551,
    solveBallNodeOut552, solveBallNodeOut553, solveBallNodeOut554, solveBallNodeOut555,
    solveBallNodeOut556, solveBallNodeOut557, solveBallNodeOut558, solveBallNodeOut559,
    solveBallNodeOut560, solveBallNodeOut561, solveBallNodeOut562, solveBallNodeOut563,
    solveBallNodeOut564, solveBallNodeOut565, solveBallNodeOut566, solveBallNodeOut567,
    solveBallNodeOut568, solveBallNodeOut569, solveBallNodeOut570, solveBallNodeOut571,
    solveBallNodeOut572, solveBallNodeOut573, solveBallNodeOut574, solveBallNodeOut575] i 0

/-- **Every node of the panel `17` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks17 :
    ∀ i < 32, SolveBallNodeChecks 17 i (solveBallPanelOut17 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node544 solveBallOutputCheck_node544,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node545 solveBallOutputCheck_node545,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node546 solveBallOutputCheck_node546,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node547 solveBallOutputCheck_node547,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node548 solveBallOutputCheck_node548,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node549 solveBallOutputCheck_node549,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node550 solveBallOutputCheck_node550,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node551 solveBallOutputCheck_node551,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node552 solveBallOutputCheck_node552,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node553 solveBallOutputCheck_node553,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node554 solveBallOutputCheck_node554,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node555 solveBallOutputCheck_node555,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node556 solveBallOutputCheck_node556,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node557 solveBallOutputCheck_node557,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node558 solveBallOutputCheck_node558,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node559 solveBallOutputCheck_node559,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node560 solveBallOutputCheck_node560,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node561 solveBallOutputCheck_node561,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node562 solveBallOutputCheck_node562,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node563 solveBallOutputCheck_node563,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node564 solveBallOutputCheck_node564,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node565 solveBallOutputCheck_node565,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node566 solveBallOutputCheck_node566,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node567 solveBallOutputCheck_node567,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node568 solveBallOutputCheck_node568,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node569 solveBallOutputCheck_node569,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node570 solveBallOutputCheck_node570,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node571 solveBallOutputCheck_node571,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node572 solveBallOutputCheck_node572,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node573 solveBallOutputCheck_node573,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node574 solveBallOutputCheck_node574,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node575 solveBallOutputCheck_node575]

/-- The outputs of the block of the solve at the `32` nodes of the panel `17`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel17 : ∀ i < 32, solveBallOut 17 i = solveBallPanelOut17 i :=
  fun i hi ↦ (solveBallPanelChecks17 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `17`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum17 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 17 solveBallPanelOut17)

/-- The literal of the panel `17` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt17 : (solveBallPanelSum17 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 17 solveBallPanelOut17 := by
  cega

/-- **The sum of the rule on the panel `17`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 17` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum17 : (solveBallPanelSum17 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 17 + zBias 256 930 :=
  solveBallPanelSumInt17.trans
    (panelPairSumInt_eq solvePanelScale 64 930 17 solveBallOut_panel17)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
