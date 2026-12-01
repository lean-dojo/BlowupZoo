/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes4
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes5
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes6
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes7
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 1 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `1` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut1`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks1`: `SolveBallNodeChecks 1 i (solveBallPanelOut1 i)` for `i < 32`.
  `solveBallOut_panel1`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum1`, `solveBallPanelSumInt1`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum1`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 1` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `32 ≤ n ≤ 63`, of the node modules
`BallNodes4.lean` to `BallNodes7.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `1`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut1 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut32, solveBallNodeOut33, solveBallNodeOut34, solveBallNodeOut35,
    solveBallNodeOut36, solveBallNodeOut37, solveBallNodeOut38, solveBallNodeOut39,
    solveBallNodeOut40, solveBallNodeOut41, solveBallNodeOut42, solveBallNodeOut43,
    solveBallNodeOut44, solveBallNodeOut45, solveBallNodeOut46, solveBallNodeOut47,
    solveBallNodeOut48, solveBallNodeOut49, solveBallNodeOut50, solveBallNodeOut51,
    solveBallNodeOut52, solveBallNodeOut53, solveBallNodeOut54, solveBallNodeOut55,
    solveBallNodeOut56, solveBallNodeOut57, solveBallNodeOut58, solveBallNodeOut59,
    solveBallNodeOut60, solveBallNodeOut61, solveBallNodeOut62, solveBallNodeOut63] i 0

/-- **Every node of the panel `1` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks1 :
    ∀ i < 32, SolveBallNodeChecks 1 i (solveBallPanelOut1 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node32 solveBallOutputCheck_node32,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node33 solveBallOutputCheck_node33,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node34 solveBallOutputCheck_node34,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node35 solveBallOutputCheck_node35,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node36 solveBallOutputCheck_node36,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node37 solveBallOutputCheck_node37,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node38 solveBallOutputCheck_node38,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node39 solveBallOutputCheck_node39,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node40 solveBallOutputCheck_node40,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node41 solveBallOutputCheck_node41,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node42 solveBallOutputCheck_node42,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node43 solveBallOutputCheck_node43,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node44 solveBallOutputCheck_node44,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node45 solveBallOutputCheck_node45,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node46 solveBallOutputCheck_node46,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node47 solveBallOutputCheck_node47,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node48 solveBallOutputCheck_node48,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node49 solveBallOutputCheck_node49,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node50 solveBallOutputCheck_node50,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node51 solveBallOutputCheck_node51,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node52 solveBallOutputCheck_node52,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node53 solveBallOutputCheck_node53,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node54 solveBallOutputCheck_node54,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node55 solveBallOutputCheck_node55,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node56 solveBallOutputCheck_node56,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node57 solveBallOutputCheck_node57,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node58 solveBallOutputCheck_node58,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node59 solveBallOutputCheck_node59,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node60 solveBallOutputCheck_node60,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node61 solveBallOutputCheck_node61,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node62 solveBallOutputCheck_node62,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node63 solveBallOutputCheck_node63]

/-- The outputs of the block of the solve at the `32` nodes of the panel `1`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel1 : ∀ i < 32, solveBallOut 1 i = solveBallPanelOut1 i :=
  fun i hi ↦ (solveBallPanelChecks1 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `1`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum1 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 1 solveBallPanelOut1)

/-- The literal of the panel `1` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt1 : (solveBallPanelSum1 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 1 solveBallPanelOut1 := by
  cega

/-- **The sum of the rule on the panel `1`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 1` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum1 : (solveBallPanelSum1 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 1 + zBias 256 930 :=
  solveBallPanelSumInt1.trans
    (panelPairSumInt_eq solvePanelScale 64 930 1 solveBallOut_panel1)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
