/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes240
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes241
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes242
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes243
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 60 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `60` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut60`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks60`: `SolveBallNodeChecks 60 i (solveBallPanelOut60 i)` for `i < 32`.
  `solveBallOut_panel60`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum60`, `solveBallPanelSumInt60`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum60`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 60` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `1920 ≤ n ≤ 1951`, of the node modules
`BallNodes240.lean` to `BallNodes243.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `60`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut60 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut1920, solveBallNodeOut1921, solveBallNodeOut1922, solveBallNodeOut1923,
    solveBallNodeOut1924, solveBallNodeOut1925, solveBallNodeOut1926, solveBallNodeOut1927,
    solveBallNodeOut1928, solveBallNodeOut1929, solveBallNodeOut1930, solveBallNodeOut1931,
    solveBallNodeOut1932, solveBallNodeOut1933, solveBallNodeOut1934, solveBallNodeOut1935,
    solveBallNodeOut1936, solveBallNodeOut1937, solveBallNodeOut1938, solveBallNodeOut1939,
    solveBallNodeOut1940, solveBallNodeOut1941, solveBallNodeOut1942, solveBallNodeOut1943,
    solveBallNodeOut1944, solveBallNodeOut1945, solveBallNodeOut1946, solveBallNodeOut1947,
    solveBallNodeOut1948, solveBallNodeOut1949, solveBallNodeOut1950, solveBallNodeOut1951] i 0

/-- **Every node of the panel `60` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks60 :
    ∀ i < 32, SolveBallNodeChecks 60 i (solveBallPanelOut60 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1920 solveBallOutputCheck_node1920,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1921 solveBallOutputCheck_node1921,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1922 solveBallOutputCheck_node1922,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1923 solveBallOutputCheck_node1923,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1924 solveBallOutputCheck_node1924,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1925 solveBallOutputCheck_node1925,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1926 solveBallOutputCheck_node1926,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1927 solveBallOutputCheck_node1927,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1928 solveBallOutputCheck_node1928,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1929 solveBallOutputCheck_node1929,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1930 solveBallOutputCheck_node1930,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1931 solveBallOutputCheck_node1931,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1932 solveBallOutputCheck_node1932,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1933 solveBallOutputCheck_node1933,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1934 solveBallOutputCheck_node1934,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1935 solveBallOutputCheck_node1935,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1936 solveBallOutputCheck_node1936,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1937 solveBallOutputCheck_node1937,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1938 solveBallOutputCheck_node1938,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1939 solveBallOutputCheck_node1939,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1940 solveBallOutputCheck_node1940,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1941 solveBallOutputCheck_node1941,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1942 solveBallOutputCheck_node1942,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1943 solveBallOutputCheck_node1943,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1944 solveBallOutputCheck_node1944,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1945 solveBallOutputCheck_node1945,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1946 solveBallOutputCheck_node1946,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1947 solveBallOutputCheck_node1947,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1948 solveBallOutputCheck_node1948,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1949 solveBallOutputCheck_node1949,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1950 solveBallOutputCheck_node1950,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1951 solveBallOutputCheck_node1951]

/-- The outputs of the block of the solve at the `32` nodes of the panel `60`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel60 : ∀ i < 32, solveBallOut 60 i = solveBallPanelOut60 i :=
  fun i hi ↦ (solveBallPanelChecks60 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `60`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum60 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 60 solveBallPanelOut60)

/-- The literal of the panel `60` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt60 : (solveBallPanelSum60 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 60 solveBallPanelOut60 := by
  cega

/-- **The sum of the rule on the panel `60`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 60` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum60 : (solveBallPanelSum60 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 60 + zBias 256 930 :=
  solveBallPanelSumInt60.trans
    (panelPairSumInt_eq solvePanelScale 64 930 60 solveBallOut_panel60)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
