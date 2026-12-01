/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes120
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes121
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes122
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes123
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 30 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `30` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut30`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks30`: `SolveBallNodeChecks 30 i (solveBallPanelOut30 i)` for `i < 32`.
  `solveBallOut_panel30`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum30`, `solveBallPanelSumInt30`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum30`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 30` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `960 ≤ n ≤ 991`, of the node modules
`BallNodes120.lean` to `BallNodes123.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `30`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut30 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut960, solveBallNodeOut961, solveBallNodeOut962, solveBallNodeOut963,
    solveBallNodeOut964, solveBallNodeOut965, solveBallNodeOut966, solveBallNodeOut967,
    solveBallNodeOut968, solveBallNodeOut969, solveBallNodeOut970, solveBallNodeOut971,
    solveBallNodeOut972, solveBallNodeOut973, solveBallNodeOut974, solveBallNodeOut975,
    solveBallNodeOut976, solveBallNodeOut977, solveBallNodeOut978, solveBallNodeOut979,
    solveBallNodeOut980, solveBallNodeOut981, solveBallNodeOut982, solveBallNodeOut983,
    solveBallNodeOut984, solveBallNodeOut985, solveBallNodeOut986, solveBallNodeOut987,
    solveBallNodeOut988, solveBallNodeOut989, solveBallNodeOut990, solveBallNodeOut991] i 0

/-- **Every node of the panel `30` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks30 :
    ∀ i < 32, SolveBallNodeChecks 30 i (solveBallPanelOut30 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node960 solveBallOutputCheck_node960,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node961 solveBallOutputCheck_node961,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node962 solveBallOutputCheck_node962,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node963 solveBallOutputCheck_node963,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node964 solveBallOutputCheck_node964,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node965 solveBallOutputCheck_node965,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node966 solveBallOutputCheck_node966,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node967 solveBallOutputCheck_node967,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node968 solveBallOutputCheck_node968,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node969 solveBallOutputCheck_node969,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node970 solveBallOutputCheck_node970,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node971 solveBallOutputCheck_node971,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node972 solveBallOutputCheck_node972,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node973 solveBallOutputCheck_node973,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node974 solveBallOutputCheck_node974,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node975 solveBallOutputCheck_node975,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node976 solveBallOutputCheck_node976,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node977 solveBallOutputCheck_node977,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node978 solveBallOutputCheck_node978,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node979 solveBallOutputCheck_node979,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node980 solveBallOutputCheck_node980,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node981 solveBallOutputCheck_node981,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node982 solveBallOutputCheck_node982,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node983 solveBallOutputCheck_node983,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node984 solveBallOutputCheck_node984,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node985 solveBallOutputCheck_node985,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node986 solveBallOutputCheck_node986,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node987 solveBallOutputCheck_node987,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node988 solveBallOutputCheck_node988,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node989 solveBallOutputCheck_node989,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node990 solveBallOutputCheck_node990,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node991 solveBallOutputCheck_node991]

/-- The outputs of the block of the solve at the `32` nodes of the panel `30`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel30 : ∀ i < 32, solveBallOut 30 i = solveBallPanelOut30 i :=
  fun i hi ↦ (solveBallPanelChecks30 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `30`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum30 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 30 solveBallPanelOut30)

/-- The literal of the panel `30` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt30 : (solveBallPanelSum30 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 30 solveBallPanelOut30 := by
  cega

/-- **The sum of the rule on the panel `30`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 30` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum30 : (solveBallPanelSum30 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 30 + zBias 256 930 :=
  solveBallPanelSumInt30.trans
    (panelPairSumInt_eq solvePanelScale 64 930 30 solveBallOut_panel30)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
