/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel0
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel1
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel2
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel3
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel4
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel5
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel6
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel7
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel8
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel9
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel10
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel11
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel12
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel13
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel14
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel15
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel16
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel17
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel18
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel19
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel20
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel21
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel22
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel23
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel24
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel25
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel26
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel27
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel28
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel29
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel30
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel31
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel32
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel33
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel34
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel35
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel36
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel37
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel38
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel39
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel40
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel41
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel42
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel43
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel44
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel45
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel46
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel47
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel48
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel49
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel50
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel51
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel52
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel53
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel54
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel55
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel56
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel57
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel58
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel59
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel60
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel61
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel62
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPanel63
public import Upstream.SymLean.Numerics.KernelLiteral
import Mathlib.Tactic.IntervalCases

/-!
# The totals of the ball family of the residual of the solve

## Motivation

The rule behind the residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) reads the value of a pair of fields from two slots of a total over the `2048` nodes of
`64` panels. Did every node pass its two checks, and what do the slots of the total hold?

## The idea

The panel modules prove the checks of their `32` nodes and store the weighted sum of the pair
rows of their nodes. The total is the sum of the `64` stored panel sums, computed by the
kernel's evaluator and checked by a second kernel run. The scaled integer weights of the
family add up to at most `14968 · 2 ^ 64`, so the signed slots of the total are the weighted
sums of the pair slots over all nodes. The value of a pair of the `30` fields of the block is
read from two of these slots where it is used.

## Main results

One example each, the November data.

* `solveBallNodeChecks_of_lt`: for `p < 64` and `i < 32` the node `i` of the panel `p` passed
  its two checks (`SolveBallNodeChecks p i out` for a stored literal `out`).
* `solveBallPanelSums`, `solveBallTotal`, `solveBallTotalInt`: the stored panel sums, their
  total, and its kernel check.
* `solveBallTotalSlot`: for `k < 930` the signed slot `k` of the total is
  `panelSlotSum solvePanelScale 64 solveBallOut k`.

## Relations

`SolveBallNodeChecks`, `solvePanelScale`, `sum_scaledNodeWeight_solvePanelScale_le`
(`BallNodeFacts.lean`); the theorems `solveBallPanelChecks<p>`, `solveBallPanelPairSum<p>` of
the panel modules; `BallRule.panelTotalNat`, `panelTotalInt`,
`totalSlot_eq_panelSlotSum_of_panelTotal` (`Exact/BallRule/PanelSumPrograms.lean`),
`BallRule.panelSlotSum` (`Exact/BallRule/PanelRule.lean`); `kernel_nat%` of
`Upstream/SymLean/Numerics/KernelLiteral.lean`. The two statements `solveBallNodeChecks_of_lt`
and `solveBallTotalSlot` are the hypotheses `hnodes` and `hslot` of
`integral_norm_sq_auxiliaryResidual_sub_smul_le_of_total` (`BallTotalClosing.lean`), which reads
the values of the pairs from the slots (`BallRule.panelGramValue_eq_totalSlot_div`).

## What stays open

Nothing beyond the checks. Which pairs of the `30` fields give the pairings of `T⁰` with the
fields `Q ψ̄_j`, the values of these pairs and the errors of the rule are not stated here.
Written by `Computation/Exact/generate-solve-ball.py`; do not edit.
-/

@[expose] public section

-- The kernel checks of this module run one after the other, so that the kernel releases the
-- numbers of one check before the next.
set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.AuxSolve

open CAS.Numerics
open NavierStokes.Nonuniqueness.Exact.BallRule (panelTotalInt panelTotalNat panelSlotSum
  totalSlot_eq_panelSlotSum_of_panelTotal)

/-- **Every node of the rule with `64` panels passed its two checks**: for `p < 64` and
`i < 32` there is a stored literal `out` with `SolveBallNodeChecks p i out`. -/
theorem solveBallNodeChecks_of_lt : ∀ p < 64, ∀ i < 32, ∃ out, SolveBallNodeChecks p i out := by
  intro p hp
  interval_cases p
  exacts [
    fun i hi ↦ ⟨_, solveBallPanelChecks0 i hi⟩, fun i hi ↦ ⟨_, solveBallPanelChecks1 i hi⟩,
    fun i hi ↦ ⟨_, solveBallPanelChecks2 i hi⟩, fun i hi ↦ ⟨_, solveBallPanelChecks3 i hi⟩,
    fun i hi ↦ ⟨_, solveBallPanelChecks4 i hi⟩, fun i hi ↦ ⟨_, solveBallPanelChecks5 i hi⟩,
    fun i hi ↦ ⟨_, solveBallPanelChecks6 i hi⟩, fun i hi ↦ ⟨_, solveBallPanelChecks7 i hi⟩,
    fun i hi ↦ ⟨_, solveBallPanelChecks8 i hi⟩, fun i hi ↦ ⟨_, solveBallPanelChecks9 i hi⟩,
    fun i hi ↦ ⟨_, solveBallPanelChecks10 i hi⟩, fun i hi ↦ ⟨_, solveBallPanelChecks11 i hi⟩,
    fun i hi ↦ ⟨_, solveBallPanelChecks12 i hi⟩, fun i hi ↦ ⟨_, solveBallPanelChecks13 i hi⟩,
    fun i hi ↦ ⟨_, solveBallPanelChecks14 i hi⟩, fun i hi ↦ ⟨_, solveBallPanelChecks15 i hi⟩,
    fun i hi ↦ ⟨_, solveBallPanelChecks16 i hi⟩, fun i hi ↦ ⟨_, solveBallPanelChecks17 i hi⟩,
    fun i hi ↦ ⟨_, solveBallPanelChecks18 i hi⟩, fun i hi ↦ ⟨_, solveBallPanelChecks19 i hi⟩,
    fun i hi ↦ ⟨_, solveBallPanelChecks20 i hi⟩, fun i hi ↦ ⟨_, solveBallPanelChecks21 i hi⟩,
    fun i hi ↦ ⟨_, solveBallPanelChecks22 i hi⟩, fun i hi ↦ ⟨_, solveBallPanelChecks23 i hi⟩,
    fun i hi ↦ ⟨_, solveBallPanelChecks24 i hi⟩, fun i hi ↦ ⟨_, solveBallPanelChecks25 i hi⟩,
    fun i hi ↦ ⟨_, solveBallPanelChecks26 i hi⟩, fun i hi ↦ ⟨_, solveBallPanelChecks27 i hi⟩,
    fun i hi ↦ ⟨_, solveBallPanelChecks28 i hi⟩, fun i hi ↦ ⟨_, solveBallPanelChecks29 i hi⟩,
    fun i hi ↦ ⟨_, solveBallPanelChecks30 i hi⟩, fun i hi ↦ ⟨_, solveBallPanelChecks31 i hi⟩,
    fun i hi ↦ ⟨_, solveBallPanelChecks32 i hi⟩, fun i hi ↦ ⟨_, solveBallPanelChecks33 i hi⟩,
    fun i hi ↦ ⟨_, solveBallPanelChecks34 i hi⟩, fun i hi ↦ ⟨_, solveBallPanelChecks35 i hi⟩,
    fun i hi ↦ ⟨_, solveBallPanelChecks36 i hi⟩, fun i hi ↦ ⟨_, solveBallPanelChecks37 i hi⟩,
    fun i hi ↦ ⟨_, solveBallPanelChecks38 i hi⟩, fun i hi ↦ ⟨_, solveBallPanelChecks39 i hi⟩,
    fun i hi ↦ ⟨_, solveBallPanelChecks40 i hi⟩, fun i hi ↦ ⟨_, solveBallPanelChecks41 i hi⟩,
    fun i hi ↦ ⟨_, solveBallPanelChecks42 i hi⟩, fun i hi ↦ ⟨_, solveBallPanelChecks43 i hi⟩,
    fun i hi ↦ ⟨_, solveBallPanelChecks44 i hi⟩, fun i hi ↦ ⟨_, solveBallPanelChecks45 i hi⟩,
    fun i hi ↦ ⟨_, solveBallPanelChecks46 i hi⟩, fun i hi ↦ ⟨_, solveBallPanelChecks47 i hi⟩,
    fun i hi ↦ ⟨_, solveBallPanelChecks48 i hi⟩, fun i hi ↦ ⟨_, solveBallPanelChecks49 i hi⟩,
    fun i hi ↦ ⟨_, solveBallPanelChecks50 i hi⟩, fun i hi ↦ ⟨_, solveBallPanelChecks51 i hi⟩,
    fun i hi ↦ ⟨_, solveBallPanelChecks52 i hi⟩, fun i hi ↦ ⟨_, solveBallPanelChecks53 i hi⟩,
    fun i hi ↦ ⟨_, solveBallPanelChecks54 i hi⟩, fun i hi ↦ ⟨_, solveBallPanelChecks55 i hi⟩,
    fun i hi ↦ ⟨_, solveBallPanelChecks56 i hi⟩, fun i hi ↦ ⟨_, solveBallPanelChecks57 i hi⟩,
    fun i hi ↦ ⟨_, solveBallPanelChecks58 i hi⟩, fun i hi ↦ ⟨_, solveBallPanelChecks59 i hi⟩,
    fun i hi ↦ ⟨_, solveBallPanelChecks60 i hi⟩, fun i hi ↦ ⟨_, solveBallPanelChecks61 i hi⟩,
    fun i hi ↦ ⟨_, solveBallPanelChecks62 i hi⟩, fun i hi ↦ ⟨_, solveBallPanelChecks63 i hi⟩]

/-- The stored sums of the `64` panels, and `0` for `p ≥ 64`. -/
noncomputable def solveBallPanelSums (p : ℕ) : ℕ :=
  List.getD [
    solveBallPanelSum0, solveBallPanelSum1, solveBallPanelSum2, solveBallPanelSum3,
    solveBallPanelSum4, solveBallPanelSum5, solveBallPanelSum6, solveBallPanelSum7,
    solveBallPanelSum8, solveBallPanelSum9, solveBallPanelSum10, solveBallPanelSum11,
    solveBallPanelSum12, solveBallPanelSum13, solveBallPanelSum14, solveBallPanelSum15,
    solveBallPanelSum16, solveBallPanelSum17, solveBallPanelSum18, solveBallPanelSum19,
    solveBallPanelSum20, solveBallPanelSum21, solveBallPanelSum22, solveBallPanelSum23,
    solveBallPanelSum24, solveBallPanelSum25, solveBallPanelSum26, solveBallPanelSum27,
    solveBallPanelSum28, solveBallPanelSum29, solveBallPanelSum30, solveBallPanelSum31,
    solveBallPanelSum32, solveBallPanelSum33, solveBallPanelSum34, solveBallPanelSum35,
    solveBallPanelSum36, solveBallPanelSum37, solveBallPanelSum38, solveBallPanelSum39,
    solveBallPanelSum40, solveBallPanelSum41, solveBallPanelSum42, solveBallPanelSum43,
    solveBallPanelSum44, solveBallPanelSum45, solveBallPanelSum46, solveBallPanelSum47,
    solveBallPanelSum48, solveBallPanelSum49, solveBallPanelSum50, solveBallPanelSum51,
    solveBallPanelSum52, solveBallPanelSum53, solveBallPanelSum54, solveBallPanelSum55,
    solveBallPanelSum56, solveBallPanelSum57, solveBallPanelSum58, solveBallPanelSum59,
    solveBallPanelSum60, solveBallPanelSum61, solveBallPanelSum62, solveBallPanelSum63] p 0

/-- The total of the family: the sum of its `64` stored panel sums, with one bias, computed by
the kernel's evaluator. -/
noncomputable def solveBallTotal : ℕ := kernel_nat% (panelTotalNat 64 930 solveBallPanelSums)

/-- The literal of the total is the total of the stored panel sums (`panelTotalInt`), by a
second kernel run. -/
theorem solveBallTotalInt : (solveBallTotal : ℤ) = panelTotalInt 64 930 solveBallPanelSums := by
  cega

/-- **The slots of the total**: for `k < 930` the signed slot `k` is the sum over the `2048`
nodes of the slot `k` of the outputs of the block of the solve with the scaled integer
weights. -/
theorem solveBallTotalSlot : ∀ k < 930,
    signedSlot 256 k solveBallTotal = panelSlotSum solvePanelScale 64 solveBallOut k := by
  intro k hk
  refine totalSlot_eq_panelSlotSum_of_panelTotal (S := 14968) (n := 930) (by norm_num)
    sum_scaledNodeWeight_solvePanelScale_le (by norm_num) solveBallOut
    (sums := solveBallPanelSums) (fun p hp ↦ ?_) solveBallTotalInt hk
  interval_cases p
  exacts [
    solveBallPanelPairSum0, solveBallPanelPairSum1, solveBallPanelPairSum2,
    solveBallPanelPairSum3, solveBallPanelPairSum4, solveBallPanelPairSum5,
    solveBallPanelPairSum6, solveBallPanelPairSum7, solveBallPanelPairSum8,
    solveBallPanelPairSum9, solveBallPanelPairSum10, solveBallPanelPairSum11,
    solveBallPanelPairSum12, solveBallPanelPairSum13, solveBallPanelPairSum14,
    solveBallPanelPairSum15, solveBallPanelPairSum16, solveBallPanelPairSum17,
    solveBallPanelPairSum18, solveBallPanelPairSum19, solveBallPanelPairSum20,
    solveBallPanelPairSum21, solveBallPanelPairSum22, solveBallPanelPairSum23,
    solveBallPanelPairSum24, solveBallPanelPairSum25, solveBallPanelPairSum26,
    solveBallPanelPairSum27, solveBallPanelPairSum28, solveBallPanelPairSum29,
    solveBallPanelPairSum30, solveBallPanelPairSum31, solveBallPanelPairSum32,
    solveBallPanelPairSum33, solveBallPanelPairSum34, solveBallPanelPairSum35,
    solveBallPanelPairSum36, solveBallPanelPairSum37, solveBallPanelPairSum38,
    solveBallPanelPairSum39, solveBallPanelPairSum40, solveBallPanelPairSum41,
    solveBallPanelPairSum42, solveBallPanelPairSum43, solveBallPanelPairSum44,
    solveBallPanelPairSum45, solveBallPanelPairSum46, solveBallPanelPairSum47,
    solveBallPanelPairSum48, solveBallPanelPairSum49, solveBallPanelPairSum50,
    solveBallPanelPairSum51, solveBallPanelPairSum52, solveBallPanelPairSum53,
    solveBallPanelPairSum54, solveBallPanelPairSum55, solveBallPanelPairSum56,
    solveBallPanelPairSum57, solveBallPanelPairSum58, solveBallPanelPairSum59,
    solveBallPanelPairSum60, solveBallPanelPairSum61, solveBallPanelPairSum62,
    solveBallPanelPairSum63]

end NavierStokes.Nonuniqueness.Exact.AuxSolve
