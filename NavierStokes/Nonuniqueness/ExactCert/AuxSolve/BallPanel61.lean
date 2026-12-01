/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes244
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes245
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes246
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes247
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 61 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `61` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut61`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks61`: `SolveBallNodeChecks 61 i (solveBallPanelOut61 i)` for `i < 32`.
  `solveBallOut_panel61`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum61`, `solveBallPanelSumInt61`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum61`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 61` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `1952 ≤ n ≤ 1983`, of the node modules
`BallNodes244.lean` to `BallNodes247.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `61`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut61 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut1952, solveBallNodeOut1953, solveBallNodeOut1954, solveBallNodeOut1955,
    solveBallNodeOut1956, solveBallNodeOut1957, solveBallNodeOut1958, solveBallNodeOut1959,
    solveBallNodeOut1960, solveBallNodeOut1961, solveBallNodeOut1962, solveBallNodeOut1963,
    solveBallNodeOut1964, solveBallNodeOut1965, solveBallNodeOut1966, solveBallNodeOut1967,
    solveBallNodeOut1968, solveBallNodeOut1969, solveBallNodeOut1970, solveBallNodeOut1971,
    solveBallNodeOut1972, solveBallNodeOut1973, solveBallNodeOut1974, solveBallNodeOut1975,
    solveBallNodeOut1976, solveBallNodeOut1977, solveBallNodeOut1978, solveBallNodeOut1979,
    solveBallNodeOut1980, solveBallNodeOut1981, solveBallNodeOut1982, solveBallNodeOut1983] i 0

/-- **Every node of the panel `61` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks61 :
    ∀ i < 32, SolveBallNodeChecks 61 i (solveBallPanelOut61 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1952 solveBallOutputCheck_node1952,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1953 solveBallOutputCheck_node1953,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1954 solveBallOutputCheck_node1954,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1955 solveBallOutputCheck_node1955,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1956 solveBallOutputCheck_node1956,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1957 solveBallOutputCheck_node1957,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1958 solveBallOutputCheck_node1958,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1959 solveBallOutputCheck_node1959,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1960 solveBallOutputCheck_node1960,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1961 solveBallOutputCheck_node1961,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1962 solveBallOutputCheck_node1962,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1963 solveBallOutputCheck_node1963,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1964 solveBallOutputCheck_node1964,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1965 solveBallOutputCheck_node1965,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1966 solveBallOutputCheck_node1966,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1967 solveBallOutputCheck_node1967,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1968 solveBallOutputCheck_node1968,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1969 solveBallOutputCheck_node1969,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1970 solveBallOutputCheck_node1970,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1971 solveBallOutputCheck_node1971,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1972 solveBallOutputCheck_node1972,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1973 solveBallOutputCheck_node1973,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1974 solveBallOutputCheck_node1974,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1975 solveBallOutputCheck_node1975,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1976 solveBallOutputCheck_node1976,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1977 solveBallOutputCheck_node1977,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1978 solveBallOutputCheck_node1978,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1979 solveBallOutputCheck_node1979,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1980 solveBallOutputCheck_node1980,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1981 solveBallOutputCheck_node1981,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1982 solveBallOutputCheck_node1982,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node1983 solveBallOutputCheck_node1983]

/-- The outputs of the block of the solve at the `32` nodes of the panel `61`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel61 : ∀ i < 32, solveBallOut 61 i = solveBallPanelOut61 i :=
  fun i hi ↦ (solveBallPanelChecks61 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `61`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum61 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 61 solveBallPanelOut61)

/-- The literal of the panel `61` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt61 : (solveBallPanelSum61 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 61 solveBallPanelOut61 := by
  cega

/-- **The sum of the rule on the panel `61`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 61` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum61 : (solveBallPanelSum61 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 61 + zBias 256 930 :=
  solveBallPanelSumInt61.trans
    (panelPairSumInt_eq solvePanelScale 64 930 61 solveBallOut_panel61)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
