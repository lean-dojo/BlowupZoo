/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes164
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes165
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes166
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes167
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 41 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `41` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut41`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks41`: `SolveBallNodeChecks 41 i (solveBallPanelOut41 i)` for `i < 32`.
  `solveBallOut_panel41`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum41`, `solveBallPanelSumInt41`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum41`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 41` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `1312 ≤ n ≤ 1343`, of the node modules
`BallNodes164.lean` to `BallNodes167.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `41`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut41 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut1312, solveBallNodeOut1313, solveBallNodeOut1314, solveBallNodeOut1315,
    solveBallNodeOut1316, solveBallNodeOut1317, solveBallNodeOut1318, solveBallNodeOut1319,
    solveBallNodeOut1320, solveBallNodeOut1321, solveBallNodeOut1322, solveBallNodeOut1323,
    solveBallNodeOut1324, solveBallNodeOut1325, solveBallNodeOut1326, solveBallNodeOut1327,
    solveBallNodeOut1328, solveBallNodeOut1329, solveBallNodeOut1330, solveBallNodeOut1331,
    solveBallNodeOut1332, solveBallNodeOut1333, solveBallNodeOut1334, solveBallNodeOut1335,
    solveBallNodeOut1336, solveBallNodeOut1337, solveBallNodeOut1338, solveBallNodeOut1339,
    solveBallNodeOut1340, solveBallNodeOut1341, solveBallNodeOut1342, solveBallNodeOut1343] i 0

/-- **Every node of the panel `41` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks41 :
    ∀ i < 32, SolveBallNodeChecks 41 i (solveBallPanelOut41 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1312 solveBallOutputCheck_node1312,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1313 solveBallOutputCheck_node1313,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1314 solveBallOutputCheck_node1314,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1315 solveBallOutputCheck_node1315,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1316 solveBallOutputCheck_node1316,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1317 solveBallOutputCheck_node1317,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1318 solveBallOutputCheck_node1318,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1319 solveBallOutputCheck_node1319,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1320 solveBallOutputCheck_node1320,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1321 solveBallOutputCheck_node1321,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1322 solveBallOutputCheck_node1322,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1323 solveBallOutputCheck_node1323,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1324 solveBallOutputCheck_node1324,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1325 solveBallOutputCheck_node1325,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1326 solveBallOutputCheck_node1326,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1327 solveBallOutputCheck_node1327,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1328 solveBallOutputCheck_node1328,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1329 solveBallOutputCheck_node1329,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1330 solveBallOutputCheck_node1330,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1331 solveBallOutputCheck_node1331,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1332 solveBallOutputCheck_node1332,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1333 solveBallOutputCheck_node1333,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1334 solveBallOutputCheck_node1334,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1335 solveBallOutputCheck_node1335,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1336 solveBallOutputCheck_node1336,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1337 solveBallOutputCheck_node1337,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1338 solveBallOutputCheck_node1338,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1339 solveBallOutputCheck_node1339,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1340 solveBallOutputCheck_node1340,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1341 solveBallOutputCheck_node1341,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1342 solveBallOutputCheck_node1342,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1343 solveBallOutputCheck_node1343]

/-- The outputs of the block of the solve at the `32` nodes of the panel `41`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel41 : ∀ i < 32, solveBallOut 41 i = solveBallPanelOut41 i :=
  fun i hi ↦ (solveBallPanelChecks41 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `41`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum41 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 41 solveBallPanelOut41)

/-- The literal of the panel `41` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt41 : (solveBallPanelSum41 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 41 solveBallPanelOut41 := by
  cega

/-- **The sum of the rule on the panel `41`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 41` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum41 : (solveBallPanelSum41 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 41 + zBias 256 930 :=
  solveBallPanelSumInt41.trans
    (panelPairSumInt_eq solvePanelScale 64 930 41 solveBallOut_panel41)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
