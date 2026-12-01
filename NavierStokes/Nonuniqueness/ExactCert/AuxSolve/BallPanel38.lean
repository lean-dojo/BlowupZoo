/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes152
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes153
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes154
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes155
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 38 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `38` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut38`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks38`: `SolveBallNodeChecks 38 i (solveBallPanelOut38 i)` for `i < 32`.
  `solveBallOut_panel38`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum38`, `solveBallPanelSumInt38`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum38`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 38` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `1216 ≤ n ≤ 1247`, of the node modules
`BallNodes152.lean` to `BallNodes155.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `38`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut38 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut1216, solveBallNodeOut1217, solveBallNodeOut1218, solveBallNodeOut1219,
    solveBallNodeOut1220, solveBallNodeOut1221, solveBallNodeOut1222, solveBallNodeOut1223,
    solveBallNodeOut1224, solveBallNodeOut1225, solveBallNodeOut1226, solveBallNodeOut1227,
    solveBallNodeOut1228, solveBallNodeOut1229, solveBallNodeOut1230, solveBallNodeOut1231,
    solveBallNodeOut1232, solveBallNodeOut1233, solveBallNodeOut1234, solveBallNodeOut1235,
    solveBallNodeOut1236, solveBallNodeOut1237, solveBallNodeOut1238, solveBallNodeOut1239,
    solveBallNodeOut1240, solveBallNodeOut1241, solveBallNodeOut1242, solveBallNodeOut1243,
    solveBallNodeOut1244, solveBallNodeOut1245, solveBallNodeOut1246, solveBallNodeOut1247] i 0

/-- **Every node of the panel `38` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks38 :
    ∀ i < 32, SolveBallNodeChecks 38 i (solveBallPanelOut38 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1216 solveBallOutputCheck_node1216,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1217 solveBallOutputCheck_node1217,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1218 solveBallOutputCheck_node1218,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1219 solveBallOutputCheck_node1219,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1220 solveBallOutputCheck_node1220,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1221 solveBallOutputCheck_node1221,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1222 solveBallOutputCheck_node1222,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1223 solveBallOutputCheck_node1223,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1224 solveBallOutputCheck_node1224,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1225 solveBallOutputCheck_node1225,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1226 solveBallOutputCheck_node1226,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1227 solveBallOutputCheck_node1227,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1228 solveBallOutputCheck_node1228,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1229 solveBallOutputCheck_node1229,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1230 solveBallOutputCheck_node1230,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1231 solveBallOutputCheck_node1231,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1232 solveBallOutputCheck_node1232,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1233 solveBallOutputCheck_node1233,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1234 solveBallOutputCheck_node1234,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1235 solveBallOutputCheck_node1235,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1236 solveBallOutputCheck_node1236,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1237 solveBallOutputCheck_node1237,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1238 solveBallOutputCheck_node1238,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1239 solveBallOutputCheck_node1239,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1240 solveBallOutputCheck_node1240,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1241 solveBallOutputCheck_node1241,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1242 solveBallOutputCheck_node1242,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1243 solveBallOutputCheck_node1243,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1244 solveBallOutputCheck_node1244,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1245 solveBallOutputCheck_node1245,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1246 solveBallOutputCheck_node1246,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1247 solveBallOutputCheck_node1247]

/-- The outputs of the block of the solve at the `32` nodes of the panel `38`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel38 : ∀ i < 32, solveBallOut 38 i = solveBallPanelOut38 i :=
  fun i hi ↦ (solveBallPanelChecks38 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `38`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum38 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 38 solveBallPanelOut38)

/-- The literal of the panel `38` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt38 : (solveBallPanelSum38 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 38 solveBallPanelOut38 := by
  cega

/-- **The sum of the rule on the panel `38`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 38` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum38 : (solveBallPanelSum38 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 38 + zBias 256 930 :=
  solveBallPanelSumInt38.trans
    (panelPairSumInt_eq solvePanelScale 64 930 38 solveBallOut_panel38)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
