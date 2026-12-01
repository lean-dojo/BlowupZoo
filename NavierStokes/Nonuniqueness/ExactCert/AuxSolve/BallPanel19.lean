/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes76
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes77
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes78
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes79
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 19 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `19` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut19`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks19`: `SolveBallNodeChecks 19 i (solveBallPanelOut19 i)` for `i < 32`.
  `solveBallOut_panel19`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum19`, `solveBallPanelSumInt19`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum19`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 19` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `608 ≤ n ≤ 639`, of the node modules
`BallNodes76.lean` to `BallNodes79.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `19`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut19 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut608, solveBallNodeOut609, solveBallNodeOut610, solveBallNodeOut611,
    solveBallNodeOut612, solveBallNodeOut613, solveBallNodeOut614, solveBallNodeOut615,
    solveBallNodeOut616, solveBallNodeOut617, solveBallNodeOut618, solveBallNodeOut619,
    solveBallNodeOut620, solveBallNodeOut621, solveBallNodeOut622, solveBallNodeOut623,
    solveBallNodeOut624, solveBallNodeOut625, solveBallNodeOut626, solveBallNodeOut627,
    solveBallNodeOut628, solveBallNodeOut629, solveBallNodeOut630, solveBallNodeOut631,
    solveBallNodeOut632, solveBallNodeOut633, solveBallNodeOut634, solveBallNodeOut635,
    solveBallNodeOut636, solveBallNodeOut637, solveBallNodeOut638, solveBallNodeOut639] i 0

/-- **Every node of the panel `19` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks19 :
    ∀ i < 32, SolveBallNodeChecks 19 i (solveBallPanelOut19 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node608 solveBallOutputCheck_node608,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node609 solveBallOutputCheck_node609,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node610 solveBallOutputCheck_node610,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node611 solveBallOutputCheck_node611,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node612 solveBallOutputCheck_node612,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node613 solveBallOutputCheck_node613,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node614 solveBallOutputCheck_node614,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node615 solveBallOutputCheck_node615,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node616 solveBallOutputCheck_node616,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node617 solveBallOutputCheck_node617,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node618 solveBallOutputCheck_node618,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node619 solveBallOutputCheck_node619,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node620 solveBallOutputCheck_node620,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node621 solveBallOutputCheck_node621,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node622 solveBallOutputCheck_node622,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node623 solveBallOutputCheck_node623,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node624 solveBallOutputCheck_node624,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node625 solveBallOutputCheck_node625,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node626 solveBallOutputCheck_node626,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node627 solveBallOutputCheck_node627,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node628 solveBallOutputCheck_node628,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node629 solveBallOutputCheck_node629,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node630 solveBallOutputCheck_node630,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node631 solveBallOutputCheck_node631,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node632 solveBallOutputCheck_node632,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node633 solveBallOutputCheck_node633,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node634 solveBallOutputCheck_node634,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node635 solveBallOutputCheck_node635,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node636 solveBallOutputCheck_node636,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node637 solveBallOutputCheck_node637,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node638 solveBallOutputCheck_node638,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node639 solveBallOutputCheck_node639]

/-- The outputs of the block of the solve at the `32` nodes of the panel `19`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel19 : ∀ i < 32, solveBallOut 19 i = solveBallPanelOut19 i :=
  fun i hi ↦ (solveBallPanelChecks19 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `19`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum19 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 19 solveBallPanelOut19)

/-- The literal of the panel `19` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt19 : (solveBallPanelSum19 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 19 solveBallPanelOut19 := by
  cega

/-- **The sum of the rule on the panel `19`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 19` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum19 : (solveBallPanelSum19 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 19 + zBias 256 930 :=
  solveBallPanelSumInt19.trans
    (panelPairSumInt_eq solvePanelScale 64 930 19 solveBallOut_panel19)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
