/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes216
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes217
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes218
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes219
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 54 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `54` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut54`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks54`: `SolveBallNodeChecks 54 i (solveBallPanelOut54 i)` for `i < 32`.
  `solveBallOut_panel54`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum54`, `solveBallPanelSumInt54`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum54`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 54` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `1728 ≤ n ≤ 1759`, of the node modules
`BallNodes216.lean` to `BallNodes219.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `54`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut54 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut1728, solveBallNodeOut1729, solveBallNodeOut1730, solveBallNodeOut1731,
    solveBallNodeOut1732, solveBallNodeOut1733, solveBallNodeOut1734, solveBallNodeOut1735,
    solveBallNodeOut1736, solveBallNodeOut1737, solveBallNodeOut1738, solveBallNodeOut1739,
    solveBallNodeOut1740, solveBallNodeOut1741, solveBallNodeOut1742, solveBallNodeOut1743,
    solveBallNodeOut1744, solveBallNodeOut1745, solveBallNodeOut1746, solveBallNodeOut1747,
    solveBallNodeOut1748, solveBallNodeOut1749, solveBallNodeOut1750, solveBallNodeOut1751,
    solveBallNodeOut1752, solveBallNodeOut1753, solveBallNodeOut1754, solveBallNodeOut1755,
    solveBallNodeOut1756, solveBallNodeOut1757, solveBallNodeOut1758, solveBallNodeOut1759] i 0

/-- **Every node of the panel `54` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks54 :
    ∀ i < 32, SolveBallNodeChecks 54 i (solveBallPanelOut54 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1728 solveBallOutputCheck_node1728,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1729 solveBallOutputCheck_node1729,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1730 solveBallOutputCheck_node1730,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1731 solveBallOutputCheck_node1731,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1732 solveBallOutputCheck_node1732,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1733 solveBallOutputCheck_node1733,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1734 solveBallOutputCheck_node1734,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1735 solveBallOutputCheck_node1735,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1736 solveBallOutputCheck_node1736,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1737 solveBallOutputCheck_node1737,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1738 solveBallOutputCheck_node1738,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1739 solveBallOutputCheck_node1739,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1740 solveBallOutputCheck_node1740,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1741 solveBallOutputCheck_node1741,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1742 solveBallOutputCheck_node1742,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1743 solveBallOutputCheck_node1743,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1744 solveBallOutputCheck_node1744,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1745 solveBallOutputCheck_node1745,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1746 solveBallOutputCheck_node1746,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1747 solveBallOutputCheck_node1747,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1748 solveBallOutputCheck_node1748,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1749 solveBallOutputCheck_node1749,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1750 solveBallOutputCheck_node1750,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1751 solveBallOutputCheck_node1751,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1752 solveBallOutputCheck_node1752,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1753 solveBallOutputCheck_node1753,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1754 solveBallOutputCheck_node1754,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1755 solveBallOutputCheck_node1755,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1756 solveBallOutputCheck_node1756,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1757 solveBallOutputCheck_node1757,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1758 solveBallOutputCheck_node1758,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1759 solveBallOutputCheck_node1759]

/-- The outputs of the block of the solve at the `32` nodes of the panel `54`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel54 : ∀ i < 32, solveBallOut 54 i = solveBallPanelOut54 i :=
  fun i hi ↦ (solveBallPanelChecks54 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `54`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum54 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 54 solveBallPanelOut54)

/-- The literal of the panel `54` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt54 : (solveBallPanelSum54 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 54 solveBallPanelOut54 := by
  cega

/-- **The sum of the rule on the panel `54`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 54` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum54 : (solveBallPanelSum54 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 54 + zBias 256 930 :=
  solveBallPanelSumInt54.trans
    (panelPairSumInt_eq solvePanelScale 64 930 54 solveBallOut_panel54)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
