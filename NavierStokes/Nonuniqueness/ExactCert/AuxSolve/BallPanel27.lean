/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes108
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes109
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes110
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes111
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 27 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `27` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut27`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks27`: `SolveBallNodeChecks 27 i (solveBallPanelOut27 i)` for `i < 32`.
  `solveBallOut_panel27`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum27`, `solveBallPanelSumInt27`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum27`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 27` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `864 ≤ n ≤ 895`, of the node modules
`BallNodes108.lean` to `BallNodes111.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `27`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut27 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut864, solveBallNodeOut865, solveBallNodeOut866, solveBallNodeOut867,
    solveBallNodeOut868, solveBallNodeOut869, solveBallNodeOut870, solveBallNodeOut871,
    solveBallNodeOut872, solveBallNodeOut873, solveBallNodeOut874, solveBallNodeOut875,
    solveBallNodeOut876, solveBallNodeOut877, solveBallNodeOut878, solveBallNodeOut879,
    solveBallNodeOut880, solveBallNodeOut881, solveBallNodeOut882, solveBallNodeOut883,
    solveBallNodeOut884, solveBallNodeOut885, solveBallNodeOut886, solveBallNodeOut887,
    solveBallNodeOut888, solveBallNodeOut889, solveBallNodeOut890, solveBallNodeOut891,
    solveBallNodeOut892, solveBallNodeOut893, solveBallNodeOut894, solveBallNodeOut895] i 0

/-- **Every node of the panel `27` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks27 :
    ∀ i < 32, SolveBallNodeChecks 27 i (solveBallPanelOut27 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node864 solveBallOutputCheck_node864,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node865 solveBallOutputCheck_node865,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node866 solveBallOutputCheck_node866,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node867 solveBallOutputCheck_node867,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node868 solveBallOutputCheck_node868,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node869 solveBallOutputCheck_node869,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node870 solveBallOutputCheck_node870,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node871 solveBallOutputCheck_node871,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node872 solveBallOutputCheck_node872,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node873 solveBallOutputCheck_node873,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node874 solveBallOutputCheck_node874,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node875 solveBallOutputCheck_node875,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node876 solveBallOutputCheck_node876,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node877 solveBallOutputCheck_node877,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node878 solveBallOutputCheck_node878,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node879 solveBallOutputCheck_node879,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node880 solveBallOutputCheck_node880,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node881 solveBallOutputCheck_node881,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node882 solveBallOutputCheck_node882,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node883 solveBallOutputCheck_node883,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node884 solveBallOutputCheck_node884,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node885 solveBallOutputCheck_node885,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node886 solveBallOutputCheck_node886,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node887 solveBallOutputCheck_node887,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node888 solveBallOutputCheck_node888,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node889 solveBallOutputCheck_node889,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node890 solveBallOutputCheck_node890,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node891 solveBallOutputCheck_node891,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node892 solveBallOutputCheck_node892,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node893 solveBallOutputCheck_node893,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node894 solveBallOutputCheck_node894,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node895 solveBallOutputCheck_node895]

/-- The outputs of the block of the solve at the `32` nodes of the panel `27`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel27 : ∀ i < 32, solveBallOut 27 i = solveBallPanelOut27 i :=
  fun i hi ↦ (solveBallPanelChecks27 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `27`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum27 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 27 solveBallPanelOut27)

/-- The literal of the panel `27` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt27 : (solveBallPanelSum27 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 27 solveBallPanelOut27 := by
  cega

/-- **The sum of the rule on the panel `27`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 27` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum27 : (solveBallPanelSum27 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 27 + zBias 256 930 :=
  solveBallPanelSumInt27.trans
    (panelPairSumInt_eq solvePanelScale 64 930 27 solveBallOut_panel27)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
