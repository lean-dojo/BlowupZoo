/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes32
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes33
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes34
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes35
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 8 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `8` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut8`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks8`: `SolveBallNodeChecks 8 i (solveBallPanelOut8 i)` for `i < 32`.
  `solveBallOut_panel8`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum8`, `solveBallPanelSumInt8`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum8`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 8` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `256 ≤ n ≤ 287`, of the node modules
`BallNodes32.lean` to `BallNodes35.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `8`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut8 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut256, solveBallNodeOut257, solveBallNodeOut258, solveBallNodeOut259,
    solveBallNodeOut260, solveBallNodeOut261, solveBallNodeOut262, solveBallNodeOut263,
    solveBallNodeOut264, solveBallNodeOut265, solveBallNodeOut266, solveBallNodeOut267,
    solveBallNodeOut268, solveBallNodeOut269, solveBallNodeOut270, solveBallNodeOut271,
    solveBallNodeOut272, solveBallNodeOut273, solveBallNodeOut274, solveBallNodeOut275,
    solveBallNodeOut276, solveBallNodeOut277, solveBallNodeOut278, solveBallNodeOut279,
    solveBallNodeOut280, solveBallNodeOut281, solveBallNodeOut282, solveBallNodeOut283,
    solveBallNodeOut284, solveBallNodeOut285, solveBallNodeOut286, solveBallNodeOut287] i 0

/-- **Every node of the panel `8` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks8 :
    ∀ i < 32, SolveBallNodeChecks 8 i (solveBallPanelOut8 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node256 solveBallOutputCheck_node256,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node257 solveBallOutputCheck_node257,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node258 solveBallOutputCheck_node258,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node259 solveBallOutputCheck_node259,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node260 solveBallOutputCheck_node260,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node261 solveBallOutputCheck_node261,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node262 solveBallOutputCheck_node262,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node263 solveBallOutputCheck_node263,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node264 solveBallOutputCheck_node264,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node265 solveBallOutputCheck_node265,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node266 solveBallOutputCheck_node266,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node267 solveBallOutputCheck_node267,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node268 solveBallOutputCheck_node268,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node269 solveBallOutputCheck_node269,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node270 solveBallOutputCheck_node270,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node271 solveBallOutputCheck_node271,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node272 solveBallOutputCheck_node272,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node273 solveBallOutputCheck_node273,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node274 solveBallOutputCheck_node274,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node275 solveBallOutputCheck_node275,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node276 solveBallOutputCheck_node276,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node277 solveBallOutputCheck_node277,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node278 solveBallOutputCheck_node278,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node279 solveBallOutputCheck_node279,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node280 solveBallOutputCheck_node280,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node281 solveBallOutputCheck_node281,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node282 solveBallOutputCheck_node282,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node283 solveBallOutputCheck_node283,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node284 solveBallOutputCheck_node284,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node285 solveBallOutputCheck_node285,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node286 solveBallOutputCheck_node286,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node287 solveBallOutputCheck_node287]

/-- The outputs of the block of the solve at the `32` nodes of the panel `8`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel8 : ∀ i < 32, solveBallOut 8 i = solveBallPanelOut8 i :=
  fun i hi ↦ (solveBallPanelChecks8 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `8`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum8 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 8 solveBallPanelOut8)

/-- The literal of the panel `8` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt8 : (solveBallPanelSum8 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 8 solveBallPanelOut8 := by
  cega

/-- **The sum of the rule on the panel `8`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 8` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum8 : (solveBallPanelSum8 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 8 + zBias 256 930 :=
  solveBallPanelSumInt8.trans
    (panelPairSumInt_eq solvePanelScale 64 930 8 solveBallOut_panel8)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
