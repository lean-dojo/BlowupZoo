/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes8
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes9
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes10
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes11
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 2 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `2` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut2`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks2`: `SolveBallNodeChecks 2 i (solveBallPanelOut2 i)` for `i < 32`.
  `solveBallOut_panel2`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum2`, `solveBallPanelSumInt2`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum2`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 2` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `64 ≤ n ≤ 95`, of the node modules
`BallNodes8.lean` to `BallNodes11.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `2`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut2 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut64, solveBallNodeOut65, solveBallNodeOut66, solveBallNodeOut67,
    solveBallNodeOut68, solveBallNodeOut69, solveBallNodeOut70, solveBallNodeOut71,
    solveBallNodeOut72, solveBallNodeOut73, solveBallNodeOut74, solveBallNodeOut75,
    solveBallNodeOut76, solveBallNodeOut77, solveBallNodeOut78, solveBallNodeOut79,
    solveBallNodeOut80, solveBallNodeOut81, solveBallNodeOut82, solveBallNodeOut83,
    solveBallNodeOut84, solveBallNodeOut85, solveBallNodeOut86, solveBallNodeOut87,
    solveBallNodeOut88, solveBallNodeOut89, solveBallNodeOut90, solveBallNodeOut91,
    solveBallNodeOut92, solveBallNodeOut93, solveBallNodeOut94, solveBallNodeOut95] i 0

/-- **Every node of the panel `2` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks2 :
    ∀ i < 32, SolveBallNodeChecks 2 i (solveBallPanelOut2 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node64 solveBallOutputCheck_node64,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node65 solveBallOutputCheck_node65,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node66 solveBallOutputCheck_node66,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node67 solveBallOutputCheck_node67,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node68 solveBallOutputCheck_node68,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node69 solveBallOutputCheck_node69,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node70 solveBallOutputCheck_node70,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node71 solveBallOutputCheck_node71,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node72 solveBallOutputCheck_node72,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node73 solveBallOutputCheck_node73,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node74 solveBallOutputCheck_node74,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node75 solveBallOutputCheck_node75,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node76 solveBallOutputCheck_node76,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node77 solveBallOutputCheck_node77,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node78 solveBallOutputCheck_node78,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node79 solveBallOutputCheck_node79,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node80 solveBallOutputCheck_node80,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node81 solveBallOutputCheck_node81,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node82 solveBallOutputCheck_node82,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node83 solveBallOutputCheck_node83,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node84 solveBallOutputCheck_node84,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node85 solveBallOutputCheck_node85,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node86 solveBallOutputCheck_node86,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node87 solveBallOutputCheck_node87,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node88 solveBallOutputCheck_node88,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node89 solveBallOutputCheck_node89,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node90 solveBallOutputCheck_node90,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node91 solveBallOutputCheck_node91,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node92 solveBallOutputCheck_node92,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node93 solveBallOutputCheck_node93,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node94 solveBallOutputCheck_node94,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node95 solveBallOutputCheck_node95]

/-- The outputs of the block of the solve at the `32` nodes of the panel `2`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel2 : ∀ i < 32, solveBallOut 2 i = solveBallPanelOut2 i :=
  fun i hi ↦ (solveBallPanelChecks2 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `2`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum2 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 2 solveBallPanelOut2)

/-- The literal of the panel `2` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt2 : (solveBallPanelSum2 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 2 solveBallPanelOut2 := by
  cega

/-- **The sum of the rule on the panel `2`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 2` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum2 : (solveBallPanelSum2 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 2 + zBias 256 930 :=
  solveBallPanelSumInt2.trans
    (panelPairSumInt_eq solvePanelScale 64 930 2 solveBallOut_panel2)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
