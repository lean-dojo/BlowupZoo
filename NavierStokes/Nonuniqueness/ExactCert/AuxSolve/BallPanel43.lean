/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes172
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes173
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes174
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes175
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 43 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `43` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut43`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks43`: `SolveBallNodeChecks 43 i (solveBallPanelOut43 i)` for `i < 32`.
  `solveBallOut_panel43`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum43`, `solveBallPanelSumInt43`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum43`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 43` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `1376 ≤ n ≤ 1407`, of the node modules
`BallNodes172.lean` to `BallNodes175.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `43`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut43 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut1376, solveBallNodeOut1377, solveBallNodeOut1378, solveBallNodeOut1379,
    solveBallNodeOut1380, solveBallNodeOut1381, solveBallNodeOut1382, solveBallNodeOut1383,
    solveBallNodeOut1384, solveBallNodeOut1385, solveBallNodeOut1386, solveBallNodeOut1387,
    solveBallNodeOut1388, solveBallNodeOut1389, solveBallNodeOut1390, solveBallNodeOut1391,
    solveBallNodeOut1392, solveBallNodeOut1393, solveBallNodeOut1394, solveBallNodeOut1395,
    solveBallNodeOut1396, solveBallNodeOut1397, solveBallNodeOut1398, solveBallNodeOut1399,
    solveBallNodeOut1400, solveBallNodeOut1401, solveBallNodeOut1402, solveBallNodeOut1403,
    solveBallNodeOut1404, solveBallNodeOut1405, solveBallNodeOut1406, solveBallNodeOut1407] i 0

/-- **Every node of the panel `43` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks43 :
    ∀ i < 32, SolveBallNodeChecks 43 i (solveBallPanelOut43 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1376 solveBallOutputCheck_node1376,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1377 solveBallOutputCheck_node1377,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1378 solveBallOutputCheck_node1378,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1379 solveBallOutputCheck_node1379,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1380 solveBallOutputCheck_node1380,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1381 solveBallOutputCheck_node1381,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1382 solveBallOutputCheck_node1382,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1383 solveBallOutputCheck_node1383,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1384 solveBallOutputCheck_node1384,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1385 solveBallOutputCheck_node1385,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1386 solveBallOutputCheck_node1386,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1387 solveBallOutputCheck_node1387,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1388 solveBallOutputCheck_node1388,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1389 solveBallOutputCheck_node1389,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1390 solveBallOutputCheck_node1390,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1391 solveBallOutputCheck_node1391,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1392 solveBallOutputCheck_node1392,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1393 solveBallOutputCheck_node1393,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1394 solveBallOutputCheck_node1394,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1395 solveBallOutputCheck_node1395,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1396 solveBallOutputCheck_node1396,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1397 solveBallOutputCheck_node1397,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1398 solveBallOutputCheck_node1398,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1399 solveBallOutputCheck_node1399,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1400 solveBallOutputCheck_node1400,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1401 solveBallOutputCheck_node1401,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1402 solveBallOutputCheck_node1402,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1403 solveBallOutputCheck_node1403,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1404 solveBallOutputCheck_node1404,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1405 solveBallOutputCheck_node1405,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1406 solveBallOutputCheck_node1406,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1407 solveBallOutputCheck_node1407]

/-- The outputs of the block of the solve at the `32` nodes of the panel `43`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel43 : ∀ i < 32, solveBallOut 43 i = solveBallPanelOut43 i :=
  fun i hi ↦ (solveBallPanelChecks43 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `43`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum43 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 43 solveBallPanelOut43)

/-- The literal of the panel `43` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt43 : (solveBallPanelSum43 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 43 solveBallPanelOut43 := by
  cega

/-- **The sum of the rule on the panel `43`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 43` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum43 : (solveBallPanelSum43 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 43 + zBias 256 930 :=
  solveBallPanelSumInt43.trans
    (panelPairSumInt_eq solvePanelScale 64 930 43 solveBallOut_panel43)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
