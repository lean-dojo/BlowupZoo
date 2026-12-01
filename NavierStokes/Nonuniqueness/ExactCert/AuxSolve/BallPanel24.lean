/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes96
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes97
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes98
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes99
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 24 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `24` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut24`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks24`: `SolveBallNodeChecks 24 i (solveBallPanelOut24 i)` for `i < 32`.
  `solveBallOut_panel24`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum24`, `solveBallPanelSumInt24`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum24`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 24` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `768 ≤ n ≤ 799`, of the node modules
`BallNodes96.lean` to `BallNodes99.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `24`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut24 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut768, solveBallNodeOut769, solveBallNodeOut770, solveBallNodeOut771,
    solveBallNodeOut772, solveBallNodeOut773, solveBallNodeOut774, solveBallNodeOut775,
    solveBallNodeOut776, solveBallNodeOut777, solveBallNodeOut778, solveBallNodeOut779,
    solveBallNodeOut780, solveBallNodeOut781, solveBallNodeOut782, solveBallNodeOut783,
    solveBallNodeOut784, solveBallNodeOut785, solveBallNodeOut786, solveBallNodeOut787,
    solveBallNodeOut788, solveBallNodeOut789, solveBallNodeOut790, solveBallNodeOut791,
    solveBallNodeOut792, solveBallNodeOut793, solveBallNodeOut794, solveBallNodeOut795,
    solveBallNodeOut796, solveBallNodeOut797, solveBallNodeOut798, solveBallNodeOut799] i 0

/-- **Every node of the panel `24` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks24 :
    ∀ i < 32, SolveBallNodeChecks 24 i (solveBallPanelOut24 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node768 solveBallOutputCheck_node768,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node769 solveBallOutputCheck_node769,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node770 solveBallOutputCheck_node770,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node771 solveBallOutputCheck_node771,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node772 solveBallOutputCheck_node772,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node773 solveBallOutputCheck_node773,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node774 solveBallOutputCheck_node774,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node775 solveBallOutputCheck_node775,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node776 solveBallOutputCheck_node776,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node777 solveBallOutputCheck_node777,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node778 solveBallOutputCheck_node778,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node779 solveBallOutputCheck_node779,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node780 solveBallOutputCheck_node780,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node781 solveBallOutputCheck_node781,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node782 solveBallOutputCheck_node782,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node783 solveBallOutputCheck_node783,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node784 solveBallOutputCheck_node784,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node785 solveBallOutputCheck_node785,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node786 solveBallOutputCheck_node786,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node787 solveBallOutputCheck_node787,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node788 solveBallOutputCheck_node788,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node789 solveBallOutputCheck_node789,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node790 solveBallOutputCheck_node790,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node791 solveBallOutputCheck_node791,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node792 solveBallOutputCheck_node792,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node793 solveBallOutputCheck_node793,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node794 solveBallOutputCheck_node794,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node795 solveBallOutputCheck_node795,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node796 solveBallOutputCheck_node796,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node797 solveBallOutputCheck_node797,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node798 solveBallOutputCheck_node798,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node799 solveBallOutputCheck_node799]

/-- The outputs of the block of the solve at the `32` nodes of the panel `24`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel24 : ∀ i < 32, solveBallOut 24 i = solveBallPanelOut24 i :=
  fun i hi ↦ (solveBallPanelChecks24 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `24`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum24 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 24 solveBallPanelOut24)

/-- The literal of the panel `24` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt24 : (solveBallPanelSum24 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 24 solveBallPanelOut24 := by
  cega

/-- **The sum of the rule on the panel `24`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 24` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum24 : (solveBallPanelSum24 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 24 + zBias 256 930 :=
  solveBallPanelSumInt24.trans
    (panelPairSumInt_eq solvePanelScale 64 930 24 solveBallOut_panel24)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
