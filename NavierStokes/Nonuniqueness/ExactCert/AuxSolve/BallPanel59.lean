/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes236
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes237
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes238
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes239
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 59 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `59` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut59`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks59`: `SolveBallNodeChecks 59 i (solveBallPanelOut59 i)` for `i < 32`.
  `solveBallOut_panel59`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum59`, `solveBallPanelSumInt59`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum59`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 59` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `1888 ≤ n ≤ 1919`, of the node modules
`BallNodes236.lean` to `BallNodes239.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `59`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut59 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut1888, solveBallNodeOut1889, solveBallNodeOut1890, solveBallNodeOut1891,
    solveBallNodeOut1892, solveBallNodeOut1893, solveBallNodeOut1894, solveBallNodeOut1895,
    solveBallNodeOut1896, solveBallNodeOut1897, solveBallNodeOut1898, solveBallNodeOut1899,
    solveBallNodeOut1900, solveBallNodeOut1901, solveBallNodeOut1902, solveBallNodeOut1903,
    solveBallNodeOut1904, solveBallNodeOut1905, solveBallNodeOut1906, solveBallNodeOut1907,
    solveBallNodeOut1908, solveBallNodeOut1909, solveBallNodeOut1910, solveBallNodeOut1911,
    solveBallNodeOut1912, solveBallNodeOut1913, solveBallNodeOut1914, solveBallNodeOut1915,
    solveBallNodeOut1916, solveBallNodeOut1917, solveBallNodeOut1918, solveBallNodeOut1919] i 0

/-- **Every node of the panel `59` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks59 :
    ∀ i < 32, SolveBallNodeChecks 59 i (solveBallPanelOut59 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1888 solveBallOutputCheck_node1888,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1889 solveBallOutputCheck_node1889,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1890 solveBallOutputCheck_node1890,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1891 solveBallOutputCheck_node1891,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1892 solveBallOutputCheck_node1892,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1893 solveBallOutputCheck_node1893,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1894 solveBallOutputCheck_node1894,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1895 solveBallOutputCheck_node1895,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1896 solveBallOutputCheck_node1896,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1897 solveBallOutputCheck_node1897,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1898 solveBallOutputCheck_node1898,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1899 solveBallOutputCheck_node1899,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1900 solveBallOutputCheck_node1900,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1901 solveBallOutputCheck_node1901,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1902 solveBallOutputCheck_node1902,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1903 solveBallOutputCheck_node1903,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1904 solveBallOutputCheck_node1904,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1905 solveBallOutputCheck_node1905,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1906 solveBallOutputCheck_node1906,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1907 solveBallOutputCheck_node1907,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1908 solveBallOutputCheck_node1908,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1909 solveBallOutputCheck_node1909,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1910 solveBallOutputCheck_node1910,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1911 solveBallOutputCheck_node1911,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1912 solveBallOutputCheck_node1912,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1913 solveBallOutputCheck_node1913,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1914 solveBallOutputCheck_node1914,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1915 solveBallOutputCheck_node1915,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1916 solveBallOutputCheck_node1916,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1917 solveBallOutputCheck_node1917,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1918 solveBallOutputCheck_node1918,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1919 solveBallOutputCheck_node1919]

/-- The outputs of the block of the solve at the `32` nodes of the panel `59`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel59 : ∀ i < 32, solveBallOut 59 i = solveBallPanelOut59 i :=
  fun i hi ↦ (solveBallPanelChecks59 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `59`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum59 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 59 solveBallPanelOut59)

/-- The literal of the panel `59` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt59 : (solveBallPanelSum59 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 59 solveBallPanelOut59 := by
  cega

/-- **The sum of the rule on the panel `59`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 59` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum59 : (solveBallPanelSum59 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 59 + zBias 256 930 :=
  solveBallPanelSumInt59.trans
    (panelPairSumInt_eq solvePanelScale 64 930 59 solveBallOut_panel59)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
