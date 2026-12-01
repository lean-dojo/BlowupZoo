/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes132
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes133
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes134
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes135
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 33 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `33` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut33`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks33`: `SolveBallNodeChecks 33 i (solveBallPanelOut33 i)` for `i < 32`.
  `solveBallOut_panel33`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum33`, `solveBallPanelSumInt33`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum33`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 33` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `1056 ≤ n ≤ 1087`, of the node modules
`BallNodes132.lean` to `BallNodes135.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `33`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut33 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut1056, solveBallNodeOut1057, solveBallNodeOut1058, solveBallNodeOut1059,
    solveBallNodeOut1060, solveBallNodeOut1061, solveBallNodeOut1062, solveBallNodeOut1063,
    solveBallNodeOut1064, solveBallNodeOut1065, solveBallNodeOut1066, solveBallNodeOut1067,
    solveBallNodeOut1068, solveBallNodeOut1069, solveBallNodeOut1070, solveBallNodeOut1071,
    solveBallNodeOut1072, solveBallNodeOut1073, solveBallNodeOut1074, solveBallNodeOut1075,
    solveBallNodeOut1076, solveBallNodeOut1077, solveBallNodeOut1078, solveBallNodeOut1079,
    solveBallNodeOut1080, solveBallNodeOut1081, solveBallNodeOut1082, solveBallNodeOut1083,
    solveBallNodeOut1084, solveBallNodeOut1085, solveBallNodeOut1086, solveBallNodeOut1087] i 0

/-- **Every node of the panel `33` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks33 :
    ∀ i < 32, SolveBallNodeChecks 33 i (solveBallPanelOut33 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1056 solveBallOutputCheck_node1056,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1057 solveBallOutputCheck_node1057,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1058 solveBallOutputCheck_node1058,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1059 solveBallOutputCheck_node1059,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1060 solveBallOutputCheck_node1060,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1061 solveBallOutputCheck_node1061,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1062 solveBallOutputCheck_node1062,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1063 solveBallOutputCheck_node1063,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1064 solveBallOutputCheck_node1064,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1065 solveBallOutputCheck_node1065,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1066 solveBallOutputCheck_node1066,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1067 solveBallOutputCheck_node1067,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1068 solveBallOutputCheck_node1068,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1069 solveBallOutputCheck_node1069,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1070 solveBallOutputCheck_node1070,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1071 solveBallOutputCheck_node1071,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1072 solveBallOutputCheck_node1072,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1073 solveBallOutputCheck_node1073,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1074 solveBallOutputCheck_node1074,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1075 solveBallOutputCheck_node1075,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1076 solveBallOutputCheck_node1076,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1077 solveBallOutputCheck_node1077,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1078 solveBallOutputCheck_node1078,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1079 solveBallOutputCheck_node1079,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1080 solveBallOutputCheck_node1080,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1081 solveBallOutputCheck_node1081,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1082 solveBallOutputCheck_node1082,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1083 solveBallOutputCheck_node1083,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1084 solveBallOutputCheck_node1084,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1085 solveBallOutputCheck_node1085,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1086 solveBallOutputCheck_node1086,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1087 solveBallOutputCheck_node1087]

/-- The outputs of the block of the solve at the `32` nodes of the panel `33`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel33 : ∀ i < 32, solveBallOut 33 i = solveBallPanelOut33 i :=
  fun i hi ↦ (solveBallPanelChecks33 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `33`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum33 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 33 solveBallPanelOut33)

/-- The literal of the panel `33` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt33 : (solveBallPanelSum33 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 33 solveBallPanelOut33 := by
  cega

/-- **The sum of the rule on the panel `33`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 33` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum33 : (solveBallPanelSum33 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 33 + zBias 256 930 :=
  solveBallPanelSumInt33.trans
    (panelPairSumInt_eq solvePanelScale 64 930 33 solveBallOut_panel33)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
