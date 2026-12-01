/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes228
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes229
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes230
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes231
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 57 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `57` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut57`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks57`: `SolveBallNodeChecks 57 i (solveBallPanelOut57 i)` for `i < 32`.
  `solveBallOut_panel57`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum57`, `solveBallPanelSumInt57`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum57`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 57` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `1824 ≤ n ≤ 1855`, of the node modules
`BallNodes228.lean` to `BallNodes231.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `57`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut57 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut1824, solveBallNodeOut1825, solveBallNodeOut1826, solveBallNodeOut1827,
    solveBallNodeOut1828, solveBallNodeOut1829, solveBallNodeOut1830, solveBallNodeOut1831,
    solveBallNodeOut1832, solveBallNodeOut1833, solveBallNodeOut1834, solveBallNodeOut1835,
    solveBallNodeOut1836, solveBallNodeOut1837, solveBallNodeOut1838, solveBallNodeOut1839,
    solveBallNodeOut1840, solveBallNodeOut1841, solveBallNodeOut1842, solveBallNodeOut1843,
    solveBallNodeOut1844, solveBallNodeOut1845, solveBallNodeOut1846, solveBallNodeOut1847,
    solveBallNodeOut1848, solveBallNodeOut1849, solveBallNodeOut1850, solveBallNodeOut1851,
    solveBallNodeOut1852, solveBallNodeOut1853, solveBallNodeOut1854, solveBallNodeOut1855] i 0

/-- **Every node of the panel `57` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks57 :
    ∀ i < 32, SolveBallNodeChecks 57 i (solveBallPanelOut57 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1824 solveBallOutputCheck_node1824,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1825 solveBallOutputCheck_node1825,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1826 solveBallOutputCheck_node1826,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1827 solveBallOutputCheck_node1827,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1828 solveBallOutputCheck_node1828,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1829 solveBallOutputCheck_node1829,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1830 solveBallOutputCheck_node1830,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1831 solveBallOutputCheck_node1831,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1832 solveBallOutputCheck_node1832,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1833 solveBallOutputCheck_node1833,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1834 solveBallOutputCheck_node1834,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1835 solveBallOutputCheck_node1835,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1836 solveBallOutputCheck_node1836,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1837 solveBallOutputCheck_node1837,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1838 solveBallOutputCheck_node1838,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1839 solveBallOutputCheck_node1839,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1840 solveBallOutputCheck_node1840,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1841 solveBallOutputCheck_node1841,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1842 solveBallOutputCheck_node1842,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1843 solveBallOutputCheck_node1843,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1844 solveBallOutputCheck_node1844,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1845 solveBallOutputCheck_node1845,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1846 solveBallOutputCheck_node1846,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1847 solveBallOutputCheck_node1847,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1848 solveBallOutputCheck_node1848,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1849 solveBallOutputCheck_node1849,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1850 solveBallOutputCheck_node1850,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1851 solveBallOutputCheck_node1851,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1852 solveBallOutputCheck_node1852,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1853 solveBallOutputCheck_node1853,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1854 solveBallOutputCheck_node1854,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1855 solveBallOutputCheck_node1855]

/-- The outputs of the block of the solve at the `32` nodes of the panel `57`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel57 : ∀ i < 32, solveBallOut 57 i = solveBallPanelOut57 i :=
  fun i hi ↦ (solveBallPanelChecks57 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `57`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum57 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 57 solveBallPanelOut57)

/-- The literal of the panel `57` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt57 : (solveBallPanelSum57 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 57 solveBallPanelOut57 := by
  cega

/-- **The sum of the rule on the panel `57`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 57` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum57 : (solveBallPanelSum57 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 57 + zBias 256 930 :=
  solveBallPanelSumInt57.trans
    (panelPairSumInt_eq solvePanelScale 64 930 57 solveBallOut_panel57)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
