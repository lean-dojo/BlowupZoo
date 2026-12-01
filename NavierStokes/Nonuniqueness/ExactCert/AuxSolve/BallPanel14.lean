/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes56
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes57
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes58
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes59
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 14 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `14` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut14`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks14`: `SolveBallNodeChecks 14 i (solveBallPanelOut14 i)` for `i < 32`.
  `solveBallOut_panel14`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum14`, `solveBallPanelSumInt14`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum14`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 14` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `448 ≤ n ≤ 479`, of the node modules
`BallNodes56.lean` to `BallNodes59.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `14`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut14 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut448, solveBallNodeOut449, solveBallNodeOut450, solveBallNodeOut451,
    solveBallNodeOut452, solveBallNodeOut453, solveBallNodeOut454, solveBallNodeOut455,
    solveBallNodeOut456, solveBallNodeOut457, solveBallNodeOut458, solveBallNodeOut459,
    solveBallNodeOut460, solveBallNodeOut461, solveBallNodeOut462, solveBallNodeOut463,
    solveBallNodeOut464, solveBallNodeOut465, solveBallNodeOut466, solveBallNodeOut467,
    solveBallNodeOut468, solveBallNodeOut469, solveBallNodeOut470, solveBallNodeOut471,
    solveBallNodeOut472, solveBallNodeOut473, solveBallNodeOut474, solveBallNodeOut475,
    solveBallNodeOut476, solveBallNodeOut477, solveBallNodeOut478, solveBallNodeOut479] i 0

/-- **Every node of the panel `14` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks14 :
    ∀ i < 32, SolveBallNodeChecks 14 i (solveBallPanelOut14 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node448 solveBallOutputCheck_node448,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node449 solveBallOutputCheck_node449,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node450 solveBallOutputCheck_node450,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node451 solveBallOutputCheck_node451,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node452 solveBallOutputCheck_node452,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node453 solveBallOutputCheck_node453,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node454 solveBallOutputCheck_node454,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node455 solveBallOutputCheck_node455,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node456 solveBallOutputCheck_node456,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node457 solveBallOutputCheck_node457,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node458 solveBallOutputCheck_node458,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node459 solveBallOutputCheck_node459,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node460 solveBallOutputCheck_node460,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node461 solveBallOutputCheck_node461,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node462 solveBallOutputCheck_node462,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node463 solveBallOutputCheck_node463,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node464 solveBallOutputCheck_node464,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node465 solveBallOutputCheck_node465,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node466 solveBallOutputCheck_node466,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node467 solveBallOutputCheck_node467,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node468 solveBallOutputCheck_node468,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node469 solveBallOutputCheck_node469,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node470 solveBallOutputCheck_node470,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node471 solveBallOutputCheck_node471,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node472 solveBallOutputCheck_node472,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node473 solveBallOutputCheck_node473,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node474 solveBallOutputCheck_node474,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node475 solveBallOutputCheck_node475,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node476 solveBallOutputCheck_node476,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node477 solveBallOutputCheck_node477,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node478 solveBallOutputCheck_node478,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node479 solveBallOutputCheck_node479]

/-- The outputs of the block of the solve at the `32` nodes of the panel `14`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel14 : ∀ i < 32, solveBallOut 14 i = solveBallPanelOut14 i :=
  fun i hi ↦ (solveBallPanelChecks14 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `14`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum14 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 14 solveBallPanelOut14)

/-- The literal of the panel `14` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt14 : (solveBallPanelSum14 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 14 solveBallPanelOut14 := by
  cega

/-- **The sum of the rule on the panel `14`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 14` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum14 : (solveBallPanelSum14 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 14 + zBias 256 930 :=
  solveBallPanelSumInt14.trans
    (panelPairSumInt_eq solvePanelScale 64 930 14 solveBallOut_panel14)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
