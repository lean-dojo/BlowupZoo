/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes92
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes93
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes94
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes95
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 23 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `23` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut23`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks23`: `SolveBallNodeChecks 23 i (solveBallPanelOut23 i)` for `i < 32`.
  `solveBallOut_panel23`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum23`, `solveBallPanelSumInt23`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum23`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 23` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `736 ≤ n ≤ 767`, of the node modules
`BallNodes92.lean` to `BallNodes95.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `23`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut23 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut736, solveBallNodeOut737, solveBallNodeOut738, solveBallNodeOut739,
    solveBallNodeOut740, solveBallNodeOut741, solveBallNodeOut742, solveBallNodeOut743,
    solveBallNodeOut744, solveBallNodeOut745, solveBallNodeOut746, solveBallNodeOut747,
    solveBallNodeOut748, solveBallNodeOut749, solveBallNodeOut750, solveBallNodeOut751,
    solveBallNodeOut752, solveBallNodeOut753, solveBallNodeOut754, solveBallNodeOut755,
    solveBallNodeOut756, solveBallNodeOut757, solveBallNodeOut758, solveBallNodeOut759,
    solveBallNodeOut760, solveBallNodeOut761, solveBallNodeOut762, solveBallNodeOut763,
    solveBallNodeOut764, solveBallNodeOut765, solveBallNodeOut766, solveBallNodeOut767] i 0

/-- **Every node of the panel `23` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks23 :
    ∀ i < 32, SolveBallNodeChecks 23 i (solveBallPanelOut23 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node736 solveBallOutputCheck_node736,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node737 solveBallOutputCheck_node737,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node738 solveBallOutputCheck_node738,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node739 solveBallOutputCheck_node739,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node740 solveBallOutputCheck_node740,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node741 solveBallOutputCheck_node741,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node742 solveBallOutputCheck_node742,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node743 solveBallOutputCheck_node743,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node744 solveBallOutputCheck_node744,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node745 solveBallOutputCheck_node745,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node746 solveBallOutputCheck_node746,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node747 solveBallOutputCheck_node747,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node748 solveBallOutputCheck_node748,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node749 solveBallOutputCheck_node749,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node750 solveBallOutputCheck_node750,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node751 solveBallOutputCheck_node751,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node752 solveBallOutputCheck_node752,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node753 solveBallOutputCheck_node753,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node754 solveBallOutputCheck_node754,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node755 solveBallOutputCheck_node755,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node756 solveBallOutputCheck_node756,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node757 solveBallOutputCheck_node757,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node758 solveBallOutputCheck_node758,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node759 solveBallOutputCheck_node759,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node760 solveBallOutputCheck_node760,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node761 solveBallOutputCheck_node761,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node762 solveBallOutputCheck_node762,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node763 solveBallOutputCheck_node763,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node764 solveBallOutputCheck_node764,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node765 solveBallOutputCheck_node765,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node766 solveBallOutputCheck_node766,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node767 solveBallOutputCheck_node767]

/-- The outputs of the block of the solve at the `32` nodes of the panel `23`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel23 : ∀ i < 32, solveBallOut 23 i = solveBallPanelOut23 i :=
  fun i hi ↦ (solveBallPanelChecks23 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `23`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum23 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 23 solveBallPanelOut23)

/-- The literal of the panel `23` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt23 : (solveBallPanelSum23 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 23 solveBallPanelOut23 := by
  cega

/-- **The sum of the rule on the panel `23`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 23` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum23 : (solveBallPanelSum23 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 23 + zBias 256 930 :=
  solveBallPanelSumInt23.trans
    (panelPairSumInt_eq solvePanelScale 64 930 23 solveBallOut_panel23)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
