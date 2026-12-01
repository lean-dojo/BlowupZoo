/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes116
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes117
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes118
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes119
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The panel 29 of the ball rule for the residual of the solve: its nodes and its sum

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums the outputs of the block of the solve over the `2048` nodes of `64` panels of the
radius. Did every node of the panel `29` pass its two checks, and which number is the sum of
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

* `solveBallPanelOut29`: the stored outputs of the nodes of the panel.
* `solveBallPanelChecks29`: `SolveBallNodeChecks 29 i (solveBallPanelOut29 i)` for `i < 32`.
  `solveBallOut_panel29`: the outputs as programs of the nodes are the stored ones.
* `solveBallPanelSum29`, `solveBallPanelSumInt29`: the literal of the weighted sum of the pair
  rows of the nodes, and its kernel check.
* `solveBallPanelPairSum29`: the stored sum is
  `panelPairSum solvePanelScale 64 930 solveBallOut 29` plus `zBias 256 930`.

## Relations

`SolveBallNodeChecks`, `solveBallNodeChecks_of_checks`, `solvePanelScale`
(`BallNodeFacts.lean`); `BallRule.panelPairSumNat`, `panelPairSumInt`, `panelPairSumInt_eq`
(`Exact/BallRule/PanelSumPrograms.lean`), `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `solveBallRowsCheck_node<n>`,
`solveBallOutputCheck_node<n>`, `928 ≤ n ≤ 959`, of the node modules
`BallNodes116.lean` to `BallNodes119.lean`; `kernel_nat%` of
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

/-- The stored outputs of the block of the solve at the node `i` of the panel `29`, and `0`
for `i ≥ 32`. -/
noncomputable def solveBallPanelOut29 (i : ℕ) : ℕ :=
  List.getD [
    solveBallNodeOut928, solveBallNodeOut929, solveBallNodeOut930, solveBallNodeOut931,
    solveBallNodeOut932, solveBallNodeOut933, solveBallNodeOut934, solveBallNodeOut935,
    solveBallNodeOut936, solveBallNodeOut937, solveBallNodeOut938, solveBallNodeOut939,
    solveBallNodeOut940, solveBallNodeOut941, solveBallNodeOut942, solveBallNodeOut943,
    solveBallNodeOut944, solveBallNodeOut945, solveBallNodeOut946, solveBallNodeOut947,
    solveBallNodeOut948, solveBallNodeOut949, solveBallNodeOut950, solveBallNodeOut951,
    solveBallNodeOut952, solveBallNodeOut953, solveBallNodeOut954, solveBallNodeOut955,
    solveBallNodeOut956, solveBallNodeOut957, solveBallNodeOut958, solveBallNodeOut959] i 0

/-- **Every node of the panel `29` passed its two checks**: for `i < 32` the output of the
node, as a program of the node, is the stored literal, its flag is `1`, the unscaled entry
rows fit `56` bits, and the two checks hold with the computed rows and the computed output. -/
theorem solveBallPanelChecks29 :
    ∀ i < 32, SolveBallNodeChecks 29 i (solveBallPanelOut29 i) := by
  intro i hi
  interval_cases i
  exacts [
    solveBallNodeChecks_of_checks solveBallRowsCheck_node928 solveBallOutputCheck_node928,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node929 solveBallOutputCheck_node929,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node930 solveBallOutputCheck_node930,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node931 solveBallOutputCheck_node931,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node932 solveBallOutputCheck_node932,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node933 solveBallOutputCheck_node933,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node934 solveBallOutputCheck_node934,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node935 solveBallOutputCheck_node935,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node936 solveBallOutputCheck_node936,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node937 solveBallOutputCheck_node937,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node938 solveBallOutputCheck_node938,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node939 solveBallOutputCheck_node939,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node940 solveBallOutputCheck_node940,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node941 solveBallOutputCheck_node941,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node942 solveBallOutputCheck_node942,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node943 solveBallOutputCheck_node943,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node944 solveBallOutputCheck_node944,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node945 solveBallOutputCheck_node945,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node946 solveBallOutputCheck_node946,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node947 solveBallOutputCheck_node947,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node948 solveBallOutputCheck_node948,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node949 solveBallOutputCheck_node949,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node950 solveBallOutputCheck_node950,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node951 solveBallOutputCheck_node951,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node952 solveBallOutputCheck_node952,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node953 solveBallOutputCheck_node953,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node954 solveBallOutputCheck_node954,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node955 solveBallOutputCheck_node955,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node956 solveBallOutputCheck_node956,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node957 solveBallOutputCheck_node957,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node958 solveBallOutputCheck_node958,
    solveBallNodeChecks_of_checks solveBallRowsCheck_node959 solveBallOutputCheck_node959]

/-- The outputs of the block of the solve at the `32` nodes of the panel `29`, as programs of
the nodes, are the stored numbers. -/
theorem solveBallOut_panel29 : ∀ i < 32, solveBallOut 29 i = solveBallPanelOut29 i :=
  fun i hi ↦ (solveBallPanelChecks29 i hi).out_eq

/-- The weighted sum of the pair rows of the `32` nodes of the panel `29`, plus the bias of
`930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def solveBallPanelSum29 : ℕ :=
  kernel_nat% (panelPairSumNat solvePanelScale 64 930 29 solveBallPanelOut29)

/-- The literal of the panel `29` is the weighted sum of the pair rows of its nodes plus the
bias (`panelPairSumInt`), by a second kernel run. -/
theorem solveBallPanelSumInt29 : (solveBallPanelSum29 : ℤ) =
    panelPairSumInt solvePanelScale 64 930 29 solveBallPanelOut29 := by
  cega

/-- **The sum of the rule on the panel `29`**: the stored sum is the sum
`panelPairSum solvePanelScale 64 930 solveBallOut 29` of the wide pair rows of the outputs of
the block of the solve at the `32` nodes with the scaled integer weights, plus
`zBias 256 930`. -/
theorem solveBallPanelPairSum29 : (solveBallPanelSum29 : ℤ) =
    panelPairSum solvePanelScale 64 930 solveBallOut 29 + zBias 256 930 :=
  solveBallPanelSumInt29.trans
    (panelPairSumInt_eq solvePanelScale 64 930 29 solveBallOut_panel29)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
