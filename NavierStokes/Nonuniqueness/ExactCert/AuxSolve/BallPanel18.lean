/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes72
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes73
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes74
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes75
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 18 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `18` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut18`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks18`: `SolveBallNodeChecks 18 i (solveBallPanelOut18 i)` for `i < 32`.
  `solveBallOut_panel18`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum18`, `solveBallPanelSumInt18`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum18`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 18` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `576 ≤ n ≤ 607`, of the node modules
`BallNodes72.lean` to `BallNodes75.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `18`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut18 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut576, solveBallNodeOut577, solveBallNodeOut578, solveBallNodeOut579,
    solveBallNodeOut580, solveBallNodeOut581, solveBallNodeOut582, solveBallNodeOut583,
    solveBallNodeOut584, solveBallNodeOut585, solveBallNodeOut586, solveBallNodeOut587,
    solveBallNodeOut588, solveBallNodeOut589, solveBallNodeOut590, solveBallNodeOut591,
    solveBallNodeOut592, solveBallNodeOut593, solveBallNodeOut594, solveBallNodeOut595,
    solveBallNodeOut596, solveBallNodeOut597, solveBallNodeOut598, solveBallNodeOut599,
    solveBallNodeOut600, solveBallNodeOut601, solveBallNodeOut602, solveBallNodeOut603,
    solveBallNodeOut604, solveBallNodeOut605, solveBallNodeOut606, solveBallNodeOut607] i 0

/-- **Every node of the panel `18` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks18 :
    ∀ i < 32, SolveBallNodeChecks 18 i (solveBallPanelOut18 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node576 solveBallOutputCheck_node576,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node577 solveBallOutputCheck_node577,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node578 solveBallOutputCheck_node578,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node579 solveBallOutputCheck_node579,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node580 solveBallOutputCheck_node580,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node581 solveBallOutputCheck_node581,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node582 solveBallOutputCheck_node582,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node583 solveBallOutputCheck_node583,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node584 solveBallOutputCheck_node584,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node585 solveBallOutputCheck_node585,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node586 solveBallOutputCheck_node586,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node587 solveBallOutputCheck_node587,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node588 solveBallOutputCheck_node588,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node589 solveBallOutputCheck_node589,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node590 solveBallOutputCheck_node590,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node591 solveBallOutputCheck_node591,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node592 solveBallOutputCheck_node592,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node593 solveBallOutputCheck_node593,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node594 solveBallOutputCheck_node594,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node595 solveBallOutputCheck_node595,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node596 solveBallOutputCheck_node596,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node597 solveBallOutputCheck_node597,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node598 solveBallOutputCheck_node598,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node599 solveBallOutputCheck_node599,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node600 solveBallOutputCheck_node600,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node601 solveBallOutputCheck_node601,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node602 solveBallOutputCheck_node602,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node603 solveBallOutputCheck_node603,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node604 solveBallOutputCheck_node604,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node605 solveBallOutputCheck_node605,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node606 solveBallOutputCheck_node606,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node607 solveBallOutputCheck_node607]

/-- The outputs of the block of the solve at the `32` nodes of the panel `18`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel18 : ∀ i < 32, solveBallOut 18 i = solveBallPanelOut18 i :=
  fun i hi ↦ (solveBallPanelChecks18 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `18`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum18 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 18 solveBallPanelOut18)

/-- The literal of the panel `18` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt18 : (solveBallPanelSum18 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 18 solveBallPanelOut18 := by
  cega

/-- **The sum of the rule on the panel `18`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 18` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum18 : (solveBallPanelSum18 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 18 + zBias 256 930 :=
  solveBallPanelSumInt18.trans
    (panelPairSumInt_eq solvePanelScale 64 930 18 solveBallOut_panel18)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
