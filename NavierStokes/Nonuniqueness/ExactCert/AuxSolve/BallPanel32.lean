/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes128
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes129
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes130
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes131
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 32 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `32` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut32`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks32`: `SolveBallNodeChecks 32 i (solveBallPanelOut32 i)` for `i < 32`.
  `solveBallOut_panel32`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum32`, `solveBallPanelSumInt32`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum32`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 32` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `1024 ≤ n ≤ 1055`, of the node modules
`BallNodes128.lean` to `BallNodes131.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `32`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut32 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut1024, solveBallNodeOut1025, solveBallNodeOut1026, solveBallNodeOut1027,
    solveBallNodeOut1028, solveBallNodeOut1029, solveBallNodeOut1030, solveBallNodeOut1031,
    solveBallNodeOut1032, solveBallNodeOut1033, solveBallNodeOut1034, solveBallNodeOut1035,
    solveBallNodeOut1036, solveBallNodeOut1037, solveBallNodeOut1038, solveBallNodeOut1039,
    solveBallNodeOut1040, solveBallNodeOut1041, solveBallNodeOut1042, solveBallNodeOut1043,
    solveBallNodeOut1044, solveBallNodeOut1045, solveBallNodeOut1046, solveBallNodeOut1047,
    solveBallNodeOut1048, solveBallNodeOut1049, solveBallNodeOut1050, solveBallNodeOut1051,
    solveBallNodeOut1052, solveBallNodeOut1053, solveBallNodeOut1054, solveBallNodeOut1055] i 0

/-- **Every node of the panel `32` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks32 :
    ∀ i < 32, SolveBallNodeChecks 32 i (solveBallPanelOut32 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1024 solveBallOutputCheck_node1024,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1025 solveBallOutputCheck_node1025,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1026 solveBallOutputCheck_node1026,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1027 solveBallOutputCheck_node1027,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1028 solveBallOutputCheck_node1028,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1029 solveBallOutputCheck_node1029,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1030 solveBallOutputCheck_node1030,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1031 solveBallOutputCheck_node1031,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1032 solveBallOutputCheck_node1032,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1033 solveBallOutputCheck_node1033,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1034 solveBallOutputCheck_node1034,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1035 solveBallOutputCheck_node1035,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1036 solveBallOutputCheck_node1036,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1037 solveBallOutputCheck_node1037,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1038 solveBallOutputCheck_node1038,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1039 solveBallOutputCheck_node1039,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1040 solveBallOutputCheck_node1040,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1041 solveBallOutputCheck_node1041,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1042 solveBallOutputCheck_node1042,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1043 solveBallOutputCheck_node1043,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1044 solveBallOutputCheck_node1044,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1045 solveBallOutputCheck_node1045,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1046 solveBallOutputCheck_node1046,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1047 solveBallOutputCheck_node1047,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1048 solveBallOutputCheck_node1048,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1049 solveBallOutputCheck_node1049,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1050 solveBallOutputCheck_node1050,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1051 solveBallOutputCheck_node1051,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1052 solveBallOutputCheck_node1052,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1053 solveBallOutputCheck_node1053,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1054 solveBallOutputCheck_node1054,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1055 solveBallOutputCheck_node1055]

/-- The outputs of the block of the solve at the `32` nodes of the panel `32`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel32 : ∀ i < 32, solveBallOut 32 i = solveBallPanelOut32 i :=
  fun i hi ↦ (solveBallPanelChecks32 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `32`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum32 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 32 solveBallPanelOut32)

/-- The literal of the panel `32` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt32 : (solveBallPanelSum32 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 32 solveBallPanelOut32 := by
  cega

/-- **The sum of the rule on the panel `32`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 32` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum32 : (solveBallPanelSum32 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 32 + zBias 256 930 :=
  solveBallPanelSumInt32.trans
    (panelPairSumInt_eq solvePanelScale 64 930 32 solveBallOut_panel32)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
