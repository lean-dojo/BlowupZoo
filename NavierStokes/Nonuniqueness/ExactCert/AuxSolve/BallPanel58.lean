/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes232
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes233
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes234
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes235
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 58 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `58` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut58`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks58`: `SolveBallNodeChecks 58 i (solveBallPanelOut58 i)` for `i < 32`.
  `solveBallOut_panel58`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum58`, `solveBallPanelSumInt58`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum58`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 58` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `1856 ≤ n ≤ 1887`, of the node modules
`BallNodes232.lean` to `BallNodes235.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `58`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut58 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut1856, solveBallNodeOut1857, solveBallNodeOut1858, solveBallNodeOut1859,
    solveBallNodeOut1860, solveBallNodeOut1861, solveBallNodeOut1862, solveBallNodeOut1863,
    solveBallNodeOut1864, solveBallNodeOut1865, solveBallNodeOut1866, solveBallNodeOut1867,
    solveBallNodeOut1868, solveBallNodeOut1869, solveBallNodeOut1870, solveBallNodeOut1871,
    solveBallNodeOut1872, solveBallNodeOut1873, solveBallNodeOut1874, solveBallNodeOut1875,
    solveBallNodeOut1876, solveBallNodeOut1877, solveBallNodeOut1878, solveBallNodeOut1879,
    solveBallNodeOut1880, solveBallNodeOut1881, solveBallNodeOut1882, solveBallNodeOut1883,
    solveBallNodeOut1884, solveBallNodeOut1885, solveBallNodeOut1886, solveBallNodeOut1887] i 0

/-- **Every node of the panel `58` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks58 :
    ∀ i < 32, SolveBallNodeChecks 58 i (solveBallPanelOut58 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1856 solveBallOutputCheck_node1856,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1857 solveBallOutputCheck_node1857,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1858 solveBallOutputCheck_node1858,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1859 solveBallOutputCheck_node1859,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1860 solveBallOutputCheck_node1860,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1861 solveBallOutputCheck_node1861,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1862 solveBallOutputCheck_node1862,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1863 solveBallOutputCheck_node1863,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1864 solveBallOutputCheck_node1864,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1865 solveBallOutputCheck_node1865,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1866 solveBallOutputCheck_node1866,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1867 solveBallOutputCheck_node1867,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1868 solveBallOutputCheck_node1868,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1869 solveBallOutputCheck_node1869,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1870 solveBallOutputCheck_node1870,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1871 solveBallOutputCheck_node1871,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1872 solveBallOutputCheck_node1872,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1873 solveBallOutputCheck_node1873,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1874 solveBallOutputCheck_node1874,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1875 solveBallOutputCheck_node1875,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1876 solveBallOutputCheck_node1876,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1877 solveBallOutputCheck_node1877,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1878 solveBallOutputCheck_node1878,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1879 solveBallOutputCheck_node1879,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1880 solveBallOutputCheck_node1880,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1881 solveBallOutputCheck_node1881,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1882 solveBallOutputCheck_node1882,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1883 solveBallOutputCheck_node1883,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1884 solveBallOutputCheck_node1884,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1885 solveBallOutputCheck_node1885,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1886 solveBallOutputCheck_node1886,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1887 solveBallOutputCheck_node1887]

/-- The outputs of the block of the solve at the `32` nodes of the panel `58`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel58 : ∀ i < 32, solveBallOut 58 i = solveBallPanelOut58 i :=
  fun i hi ↦ (solveBallPanelChecks58 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `58`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum58 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 58 solveBallPanelOut58)

/-- The literal of the panel `58` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt58 : (solveBallPanelSum58 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 58 solveBallPanelOut58 := by
  cega

/-- **The sum of the rule on the panel `58`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 58` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum58 : (solveBallPanelSum58 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 58 + zBias 256 930 :=
  solveBallPanelSumInt58.trans
    (panelPairSumInt_eq solvePanelScale 64 930 58 solveBallOut_panel58)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
