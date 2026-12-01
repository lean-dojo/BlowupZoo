/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes12
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes13
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes14
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes15
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 3 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `3` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut3`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks3`: `SolveBallNodeChecks 3 i (solveBallPanelOut3 i)` for `i < 32`.
  `solveBallOut_panel3`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum3`, `solveBallPanelSumInt3`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum3`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 3` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `96 ≤ n ≤ 127`, of the node modules
`BallNodes12.lean` to `BallNodes15.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `3`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut3 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut96, solveBallNodeOut97, solveBallNodeOut98, solveBallNodeOut99,
    solveBallNodeOut100, solveBallNodeOut101, solveBallNodeOut102, solveBallNodeOut103,
    solveBallNodeOut104, solveBallNodeOut105, solveBallNodeOut106, solveBallNodeOut107,
    solveBallNodeOut108, solveBallNodeOut109, solveBallNodeOut110, solveBallNodeOut111,
    solveBallNodeOut112, solveBallNodeOut113, solveBallNodeOut114, solveBallNodeOut115,
    solveBallNodeOut116, solveBallNodeOut117, solveBallNodeOut118, solveBallNodeOut119,
    solveBallNodeOut120, solveBallNodeOut121, solveBallNodeOut122, solveBallNodeOut123,
    solveBallNodeOut124, solveBallNodeOut125, solveBallNodeOut126, solveBallNodeOut127] i 0

/-- **Every node of the panel `3` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks3 :
    ∀ i < 32, SolveBallNodeChecks 3 i (solveBallPanelOut3 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node96 solveBallOutputCheck_node96,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node97 solveBallOutputCheck_node97,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node98 solveBallOutputCheck_node98,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node99 solveBallOutputCheck_node99,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node100 solveBallOutputCheck_node100,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node101 solveBallOutputCheck_node101,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node102 solveBallOutputCheck_node102,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node103 solveBallOutputCheck_node103,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node104 solveBallOutputCheck_node104,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node105 solveBallOutputCheck_node105,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node106 solveBallOutputCheck_node106,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node107 solveBallOutputCheck_node107,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node108 solveBallOutputCheck_node108,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node109 solveBallOutputCheck_node109,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node110 solveBallOutputCheck_node110,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node111 solveBallOutputCheck_node111,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node112 solveBallOutputCheck_node112,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node113 solveBallOutputCheck_node113,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node114 solveBallOutputCheck_node114,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node115 solveBallOutputCheck_node115,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node116 solveBallOutputCheck_node116,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node117 solveBallOutputCheck_node117,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node118 solveBallOutputCheck_node118,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node119 solveBallOutputCheck_node119,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node120 solveBallOutputCheck_node120,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node121 solveBallOutputCheck_node121,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node122 solveBallOutputCheck_node122,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node123 solveBallOutputCheck_node123,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node124 solveBallOutputCheck_node124,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node125 solveBallOutputCheck_node125,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node126 solveBallOutputCheck_node126,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node127 solveBallOutputCheck_node127]

/-- The outputs of the block of the solve at the `32` nodes of the panel `3`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel3 : ∀ i < 32, solveBallOut 3 i = solveBallPanelOut3 i :=
  fun i hi ↦ (solveBallPanelChecks3 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `3`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum3 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 3 solveBallPanelOut3)

/-- The literal of the panel `3` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt3 : (solveBallPanelSum3 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 3 solveBallPanelOut3 := by
  cega

/-- **The sum of the rule on the panel `3`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 3` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum3 : (solveBallPanelSum3 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 3 + zBias 256 930 :=
  solveBallPanelSumInt3.trans
    (panelPairSumInt_eq solvePanelScale 64 930 3 solveBallOut_panel3)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
