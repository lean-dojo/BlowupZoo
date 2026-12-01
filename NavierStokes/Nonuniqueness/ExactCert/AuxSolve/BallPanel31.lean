/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes124
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes125
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes126
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes127
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 31 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `31` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut31`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks31`: `SolveBallNodeChecks 31 i (solveBallPanelOut31 i)` for `i < 32`.
  `solveBallOut_panel31`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum31`, `solveBallPanelSumInt31`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum31`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 31` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `992 ≤ n ≤ 1023`, of the node modules
`BallNodes124.lean` to `BallNodes127.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `31`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut31 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut992, solveBallNodeOut993, solveBallNodeOut994, solveBallNodeOut995,
    solveBallNodeOut996, solveBallNodeOut997, solveBallNodeOut998, solveBallNodeOut999,
    solveBallNodeOut1000, solveBallNodeOut1001, solveBallNodeOut1002, solveBallNodeOut1003,
    solveBallNodeOut1004, solveBallNodeOut1005, solveBallNodeOut1006, solveBallNodeOut1007,
    solveBallNodeOut1008, solveBallNodeOut1009, solveBallNodeOut1010, solveBallNodeOut1011,
    solveBallNodeOut1012, solveBallNodeOut1013, solveBallNodeOut1014, solveBallNodeOut1015,
    solveBallNodeOut1016, solveBallNodeOut1017, solveBallNodeOut1018, solveBallNodeOut1019,
    solveBallNodeOut1020, solveBallNodeOut1021, solveBallNodeOut1022, solveBallNodeOut1023] i 0

/-- **Every node of the panel `31` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks31 :
    ∀ i < 32, SolveBallNodeChecks 31 i (solveBallPanelOut31 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node992 solveBallOutputCheck_node992,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node993 solveBallOutputCheck_node993,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node994 solveBallOutputCheck_node994,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node995 solveBallOutputCheck_node995,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node996 solveBallOutputCheck_node996,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node997 solveBallOutputCheck_node997,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node998 solveBallOutputCheck_node998,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node999 solveBallOutputCheck_node999,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1000 solveBallOutputCheck_node1000,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1001 solveBallOutputCheck_node1001,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1002 solveBallOutputCheck_node1002,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1003 solveBallOutputCheck_node1003,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1004 solveBallOutputCheck_node1004,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1005 solveBallOutputCheck_node1005,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1006 solveBallOutputCheck_node1006,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1007 solveBallOutputCheck_node1007,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1008 solveBallOutputCheck_node1008,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1009 solveBallOutputCheck_node1009,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1010 solveBallOutputCheck_node1010,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1011 solveBallOutputCheck_node1011,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1012 solveBallOutputCheck_node1012,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1013 solveBallOutputCheck_node1013,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1014 solveBallOutputCheck_node1014,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1015 solveBallOutputCheck_node1015,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1016 solveBallOutputCheck_node1016,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1017 solveBallOutputCheck_node1017,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1018 solveBallOutputCheck_node1018,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1019 solveBallOutputCheck_node1019,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1020 solveBallOutputCheck_node1020,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1021 solveBallOutputCheck_node1021,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1022 solveBallOutputCheck_node1022,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1023 solveBallOutputCheck_node1023]

/-- The outputs of the block of the solve at the `32` nodes of the panel `31`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel31 : ∀ i < 32, solveBallOut 31 i = solveBallPanelOut31 i :=
  fun i hi ↦ (solveBallPanelChecks31 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `31`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum31 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 31 solveBallPanelOut31)

/-- The literal of the panel `31` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt31 : (solveBallPanelSum31 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 31 solveBallPanelOut31 := by
  cega

/-- **The sum of the rule on the panel `31`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 31` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum31 : (solveBallPanelSum31 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 31 + zBias 256 930 :=
  solveBallPanelSumInt31.trans
    (panelPairSumInt_eq solvePanelScale 64 930 31 solveBallOut_panel31)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
