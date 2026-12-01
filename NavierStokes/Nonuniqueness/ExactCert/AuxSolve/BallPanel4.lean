/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes16
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes17
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes18
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes19
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 4 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `4` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut4`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks4`: `SolveBallNodeChecks 4 i (solveBallPanelOut4 i)` for `i < 32`.
  `solveBallOut_panel4`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum4`, `solveBallPanelSumInt4`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum4`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 4` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `128 ≤ n ≤ 159`, of the node modules
`BallNodes16.lean` to `BallNodes19.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `4`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut4 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut128, solveBallNodeOut129, solveBallNodeOut130, solveBallNodeOut131,
    solveBallNodeOut132, solveBallNodeOut133, solveBallNodeOut134, solveBallNodeOut135,
    solveBallNodeOut136, solveBallNodeOut137, solveBallNodeOut138, solveBallNodeOut139,
    solveBallNodeOut140, solveBallNodeOut141, solveBallNodeOut142, solveBallNodeOut143,
    solveBallNodeOut144, solveBallNodeOut145, solveBallNodeOut146, solveBallNodeOut147,
    solveBallNodeOut148, solveBallNodeOut149, solveBallNodeOut150, solveBallNodeOut151,
    solveBallNodeOut152, solveBallNodeOut153, solveBallNodeOut154, solveBallNodeOut155,
    solveBallNodeOut156, solveBallNodeOut157, solveBallNodeOut158, solveBallNodeOut159] i 0

/-- **Every node of the panel `4` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks4 :
    ∀ i < 32, SolveBallNodeChecks 4 i (solveBallPanelOut4 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node128 solveBallOutputCheck_node128,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node129 solveBallOutputCheck_node129,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node130 solveBallOutputCheck_node130,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node131 solveBallOutputCheck_node131,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node132 solveBallOutputCheck_node132,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node133 solveBallOutputCheck_node133,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node134 solveBallOutputCheck_node134,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node135 solveBallOutputCheck_node135,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node136 solveBallOutputCheck_node136,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node137 solveBallOutputCheck_node137,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node138 solveBallOutputCheck_node138,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node139 solveBallOutputCheck_node139,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node140 solveBallOutputCheck_node140,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node141 solveBallOutputCheck_node141,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node142 solveBallOutputCheck_node142,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node143 solveBallOutputCheck_node143,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node144 solveBallOutputCheck_node144,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node145 solveBallOutputCheck_node145,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node146 solveBallOutputCheck_node146,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node147 solveBallOutputCheck_node147,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node148 solveBallOutputCheck_node148,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node149 solveBallOutputCheck_node149,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node150 solveBallOutputCheck_node150,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node151 solveBallOutputCheck_node151,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node152 solveBallOutputCheck_node152,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node153 solveBallOutputCheck_node153,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node154 solveBallOutputCheck_node154,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node155 solveBallOutputCheck_node155,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node156 solveBallOutputCheck_node156,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node157 solveBallOutputCheck_node157,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node158 solveBallOutputCheck_node158,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node159 solveBallOutputCheck_node159]

/-- The outputs of the block of the solve at the `32` nodes of the panel `4`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel4 : ∀ i < 32, solveBallOut 4 i = solveBallPanelOut4 i :=
  fun i hi ↦ (solveBallPanelChecks4 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `4`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum4 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 4 solveBallPanelOut4)

/-- The literal of the panel `4` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt4 : (solveBallPanelSum4 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 4 solveBallPanelOut4 := by
  cega

/-- **The sum of the rule on the panel `4`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 4` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum4 : (solveBallPanelSum4 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 4 + zBias 256 930 :=
  solveBallPanelSumInt4.trans
    (panelPairSumInt_eq solvePanelScale 64 930 4 solveBallOut_panel4)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
