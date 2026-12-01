/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes252
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes253
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes254
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes255
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 63 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `63` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut63`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks63`: `SolveBallNodeChecks 63 i (solveBallPanelOut63 i)` for `i < 32`.
  `solveBallOut_panel63`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum63`, `solveBallPanelSumInt63`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum63`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 63` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `2016 ≤ n ≤ 2047`, of the node modules
`BallNodes252.lean` to `BallNodes255.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `63`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut63 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut2016, solveBallNodeOut2017, solveBallNodeOut2018, solveBallNodeOut2019,
    solveBallNodeOut2020, solveBallNodeOut2021, solveBallNodeOut2022, solveBallNodeOut2023,
    solveBallNodeOut2024, solveBallNodeOut2025, solveBallNodeOut2026, solveBallNodeOut2027,
    solveBallNodeOut2028, solveBallNodeOut2029, solveBallNodeOut2030, solveBallNodeOut2031,
    solveBallNodeOut2032, solveBallNodeOut2033, solveBallNodeOut2034, solveBallNodeOut2035,
    solveBallNodeOut2036, solveBallNodeOut2037, solveBallNodeOut2038, solveBallNodeOut2039,
    solveBallNodeOut2040, solveBallNodeOut2041, solveBallNodeOut2042, solveBallNodeOut2043,
    solveBallNodeOut2044, solveBallNodeOut2045, solveBallNodeOut2046, solveBallNodeOut2047] i 0

/-- **Every node of the panel `63` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks63 :
    ∀ i < 32, SolveBallNodeChecks 63 i (solveBallPanelOut63 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2016 solveBallOutputCheck_node2016,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2017 solveBallOutputCheck_node2017,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2018 solveBallOutputCheck_node2018,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2019 solveBallOutputCheck_node2019,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2020 solveBallOutputCheck_node2020,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2021 solveBallOutputCheck_node2021,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2022 solveBallOutputCheck_node2022,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2023 solveBallOutputCheck_node2023,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2024 solveBallOutputCheck_node2024,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2025 solveBallOutputCheck_node2025,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2026 solveBallOutputCheck_node2026,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2027 solveBallOutputCheck_node2027,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2028 solveBallOutputCheck_node2028,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2029 solveBallOutputCheck_node2029,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2030 solveBallOutputCheck_node2030,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2031 solveBallOutputCheck_node2031,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2032 solveBallOutputCheck_node2032,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2033 solveBallOutputCheck_node2033,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2034 solveBallOutputCheck_node2034,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2035 solveBallOutputCheck_node2035,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2036 solveBallOutputCheck_node2036,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2037 solveBallOutputCheck_node2037,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2038 solveBallOutputCheck_node2038,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2039 solveBallOutputCheck_node2039,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2040 solveBallOutputCheck_node2040,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2041 solveBallOutputCheck_node2041,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2042 solveBallOutputCheck_node2042,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2043 solveBallOutputCheck_node2043,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2044 solveBallOutputCheck_node2044,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2045 solveBallOutputCheck_node2045,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2046 solveBallOutputCheck_node2046,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node2047 solveBallOutputCheck_node2047]

/-- The outputs of the block of the solve at the `32` nodes of the panel `63`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel63 : ∀ i < 32, solveBallOut 63 i = solveBallPanelOut63 i :=
  fun i hi ↦ (solveBallPanelChecks63 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `63`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum63 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 63 solveBallPanelOut63)

/-- The literal of the panel `63` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt63 : (solveBallPanelSum63 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 63 solveBallPanelOut63 := by
  cega

/-- **The sum of the rule on the panel `63`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 63` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum63 : (solveBallPanelSum63 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 63 + zBias 256 930 :=
  solveBallPanelSumInt63.trans
    (panelPairSumInt_eq solvePanelScale 64 930 63 solveBallOut_panel63)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
