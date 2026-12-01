/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes104
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes105
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes106
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes107
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 26 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `26` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut26`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks26`: `SolveBallNodeChecks 26 i (solveBallPanelOut26 i)` for `i < 32`.
  `solveBallOut_panel26`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum26`, `solveBallPanelSumInt26`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum26`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 26` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `832 ≤ n ≤ 863`, of the node modules
`BallNodes104.lean` to `BallNodes107.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `26`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut26 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut832, solveBallNodeOut833, solveBallNodeOut834, solveBallNodeOut835,
    solveBallNodeOut836, solveBallNodeOut837, solveBallNodeOut838, solveBallNodeOut839,
    solveBallNodeOut840, solveBallNodeOut841, solveBallNodeOut842, solveBallNodeOut843,
    solveBallNodeOut844, solveBallNodeOut845, solveBallNodeOut846, solveBallNodeOut847,
    solveBallNodeOut848, solveBallNodeOut849, solveBallNodeOut850, solveBallNodeOut851,
    solveBallNodeOut852, solveBallNodeOut853, solveBallNodeOut854, solveBallNodeOut855,
    solveBallNodeOut856, solveBallNodeOut857, solveBallNodeOut858, solveBallNodeOut859,
    solveBallNodeOut860, solveBallNodeOut861, solveBallNodeOut862, solveBallNodeOut863] i 0

/-- **Every node of the panel `26` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks26 :
    ∀ i < 32, SolveBallNodeChecks 26 i (solveBallPanelOut26 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node832 solveBallOutputCheck_node832,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node833 solveBallOutputCheck_node833,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node834 solveBallOutputCheck_node834,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node835 solveBallOutputCheck_node835,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node836 solveBallOutputCheck_node836,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node837 solveBallOutputCheck_node837,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node838 solveBallOutputCheck_node838,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node839 solveBallOutputCheck_node839,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node840 solveBallOutputCheck_node840,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node841 solveBallOutputCheck_node841,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node842 solveBallOutputCheck_node842,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node843 solveBallOutputCheck_node843,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node844 solveBallOutputCheck_node844,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node845 solveBallOutputCheck_node845,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node846 solveBallOutputCheck_node846,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node847 solveBallOutputCheck_node847,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node848 solveBallOutputCheck_node848,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node849 solveBallOutputCheck_node849,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node850 solveBallOutputCheck_node850,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node851 solveBallOutputCheck_node851,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node852 solveBallOutputCheck_node852,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node853 solveBallOutputCheck_node853,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node854 solveBallOutputCheck_node854,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node855 solveBallOutputCheck_node855,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node856 solveBallOutputCheck_node856,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node857 solveBallOutputCheck_node857,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node858 solveBallOutputCheck_node858,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node859 solveBallOutputCheck_node859,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node860 solveBallOutputCheck_node860,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node861 solveBallOutputCheck_node861,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node862 solveBallOutputCheck_node862,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node863 solveBallOutputCheck_node863]

/-- The outputs of the block of the solve at the `32` nodes of the panel `26`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel26 : ∀ i < 32, solveBallOut 26 i = solveBallPanelOut26 i :=
  fun i hi ↦ (solveBallPanelChecks26 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `26`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum26 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 26 solveBallPanelOut26)

/-- The literal of the panel `26` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt26 : (solveBallPanelSum26 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 26 solveBallPanelOut26 := by
  cega

/-- **The sum of the rule on the panel `26`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 26` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum26 : (solveBallPanelSum26 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 26 + zBias 256 930 :=
  solveBallPanelSumInt26.trans
    (panelPairSumInt_eq solvePanelScale 64 930 26 solveBallOut_panel26)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
