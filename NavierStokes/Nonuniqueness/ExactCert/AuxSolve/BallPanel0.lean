/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes0
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes1
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes2
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes3
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 0 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `0` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut0`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks0`: `SolveBallNodeChecks 0 i (solveBallPanelOut0 i)` for `i < 32`.
  `solveBallOut_panel0`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum0`, `solveBallPanelSumInt0`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum0`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 0` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `0 ≤ n ≤ 31`, of the node modules
`BallNodes0.lean` to `BallNodes3.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `0`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut0 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut0, solveBallNodeOut1, solveBallNodeOut2, solveBallNodeOut3,
    solveBallNodeOut4, solveBallNodeOut5, solveBallNodeOut6, solveBallNodeOut7,
    solveBallNodeOut8, solveBallNodeOut9, solveBallNodeOut10, solveBallNodeOut11,
    solveBallNodeOut12, solveBallNodeOut13, solveBallNodeOut14, solveBallNodeOut15,
    solveBallNodeOut16, solveBallNodeOut17, solveBallNodeOut18, solveBallNodeOut19,
    solveBallNodeOut20, solveBallNodeOut21, solveBallNodeOut22, solveBallNodeOut23,
    solveBallNodeOut24, solveBallNodeOut25, solveBallNodeOut26, solveBallNodeOut27,
    solveBallNodeOut28, solveBallNodeOut29, solveBallNodeOut30, solveBallNodeOut31] i 0

/-- **Every node of the panel `0` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks0 :
    ∀ i < 32, SolveBallNodeChecks 0 i (solveBallPanelOut0 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node0 solveBallOutputCheck_node0,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1 solveBallOutputCheck_node1,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2 solveBallOutputCheck_node2,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node3 solveBallOutputCheck_node3,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node4 solveBallOutputCheck_node4,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node5 solveBallOutputCheck_node5,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node6 solveBallOutputCheck_node6,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node7 solveBallOutputCheck_node7,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node8 solveBallOutputCheck_node8,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node9 solveBallOutputCheck_node9,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node10 solveBallOutputCheck_node10,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node11 solveBallOutputCheck_node11,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node12 solveBallOutputCheck_node12,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node13 solveBallOutputCheck_node13,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node14 solveBallOutputCheck_node14,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node15 solveBallOutputCheck_node15,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node16 solveBallOutputCheck_node16,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node17 solveBallOutputCheck_node17,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node18 solveBallOutputCheck_node18,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node19 solveBallOutputCheck_node19,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node20 solveBallOutputCheck_node20,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node21 solveBallOutputCheck_node21,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node22 solveBallOutputCheck_node22,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node23 solveBallOutputCheck_node23,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node24 solveBallOutputCheck_node24,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node25 solveBallOutputCheck_node25,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node26 solveBallOutputCheck_node26,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node27 solveBallOutputCheck_node27,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node28 solveBallOutputCheck_node28,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node29 solveBallOutputCheck_node29,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node30 solveBallOutputCheck_node30,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node31 solveBallOutputCheck_node31]

/-- The outputs of the block of the solve at the `32` nodes of the panel `0`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel0 : ∀ i < 32, solveBallOut 0 i = solveBallPanelOut0 i :=
  fun i hi ↦ (solveBallPanelChecks0 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `0`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum0 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 0 solveBallPanelOut0)

/-- The literal of the panel `0` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt0 : (solveBallPanelSum0 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 0 solveBallPanelOut0 := by
  cega

/-- **The sum of the rule on the panel `0`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 0` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum0 : (solveBallPanelSum0 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 0 + zBias 256 930 :=
  solveBallPanelSumInt0.trans
    (panelPairSumInt_eq solvePanelScale 64 930 0 solveBallOut_panel0)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
