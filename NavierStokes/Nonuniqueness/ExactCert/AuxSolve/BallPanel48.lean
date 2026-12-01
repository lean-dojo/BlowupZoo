/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes192
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes193
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes194
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes195
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 48 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `48` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut48`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks48`: `SolveBallNodeChecks 48 i (solveBallPanelOut48 i)` for `i < 32`.
  `solveBallOut_panel48`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum48`, `solveBallPanelSumInt48`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum48`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 48` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `1536 ≤ n ≤ 1567`, of the node modules
`BallNodes192.lean` to `BallNodes195.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `48`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut48 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut1536, solveBallNodeOut1537, solveBallNodeOut1538, solveBallNodeOut1539,
    solveBallNodeOut1540, solveBallNodeOut1541, solveBallNodeOut1542, solveBallNodeOut1543,
    solveBallNodeOut1544, solveBallNodeOut1545, solveBallNodeOut1546, solveBallNodeOut1547,
    solveBallNodeOut1548, solveBallNodeOut1549, solveBallNodeOut1550, solveBallNodeOut1551,
    solveBallNodeOut1552, solveBallNodeOut1553, solveBallNodeOut1554, solveBallNodeOut1555,
    solveBallNodeOut1556, solveBallNodeOut1557, solveBallNodeOut1558, solveBallNodeOut1559,
    solveBallNodeOut1560, solveBallNodeOut1561, solveBallNodeOut1562, solveBallNodeOut1563,
    solveBallNodeOut1564, solveBallNodeOut1565, solveBallNodeOut1566, solveBallNodeOut1567] i 0

/-- **Every node of the panel `48` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks48 :
    ∀ i < 32, SolveBallNodeChecks 48 i (solveBallPanelOut48 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1536 solveBallOutputCheck_node1536,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1537 solveBallOutputCheck_node1537,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1538 solveBallOutputCheck_node1538,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1539 solveBallOutputCheck_node1539,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1540 solveBallOutputCheck_node1540,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1541 solveBallOutputCheck_node1541,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1542 solveBallOutputCheck_node1542,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1543 solveBallOutputCheck_node1543,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1544 solveBallOutputCheck_node1544,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1545 solveBallOutputCheck_node1545,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1546 solveBallOutputCheck_node1546,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1547 solveBallOutputCheck_node1547,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1548 solveBallOutputCheck_node1548,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1549 solveBallOutputCheck_node1549,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1550 solveBallOutputCheck_node1550,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1551 solveBallOutputCheck_node1551,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1552 solveBallOutputCheck_node1552,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1553 solveBallOutputCheck_node1553,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1554 solveBallOutputCheck_node1554,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1555 solveBallOutputCheck_node1555,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1556 solveBallOutputCheck_node1556,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1557 solveBallOutputCheck_node1557,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1558 solveBallOutputCheck_node1558,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1559 solveBallOutputCheck_node1559,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1560 solveBallOutputCheck_node1560,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1561 solveBallOutputCheck_node1561,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1562 solveBallOutputCheck_node1562,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1563 solveBallOutputCheck_node1563,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1564 solveBallOutputCheck_node1564,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1565 solveBallOutputCheck_node1565,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1566 solveBallOutputCheck_node1566,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1567 solveBallOutputCheck_node1567]

/-- The outputs of the block of the solve at the `32` nodes of the panel `48`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel48 : ∀ i < 32, solveBallOut 48 i = solveBallPanelOut48 i :=
  fun i hi ↦ (solveBallPanelChecks48 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `48`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum48 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 48 solveBallPanelOut48)

/-- The literal of the panel `48` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt48 : (solveBallPanelSum48 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 48 solveBallPanelOut48 := by
  cega

/-- **The sum of the rule on the panel `48`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 48` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum48 : (solveBallPanelSum48 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 48 + zBias 256 930 :=
  solveBallPanelSumInt48.trans
    (panelPairSumInt_eq solvePanelScale 64 930 48 solveBallOut_panel48)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
