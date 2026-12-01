/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel8
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel9
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel10
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel11
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel12
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel13
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel14
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel15
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel16
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel17
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel18
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel19
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel20
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel21
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel22
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel23
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel24
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel25
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel26
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel27
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel28
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel29
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel30
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel31
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel32
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel33
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel34
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel35
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel36
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel37
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel38
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel39
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel40
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel41
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel42
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel43
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel44
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel45
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel46
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel47
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel48
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel49
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel50
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel51
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel52
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel53
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel54
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel55
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel56
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel57
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel58
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel59
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel60
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel61
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel62
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Panel63
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.TotalSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The totals of the ball family of the odd residual columns

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) reads the value of a pair of fields from two slots of a total over the `2048` nodes of
`64` panels. Did every node pass its six checks, and what do the slots of the five totals, one
for each block of fields, hold?

## The idea

The panel modules prove the checks of their `32` nodes and store, for each block, the weighted
sum of the pair rows of their nodes. The total of a block is the sum of the `64` stored panel
sums, computed by the kernel's evaluator and checked by a second kernel run. Its signed slots
are then the weighted sums of the pair slots over all nodes (`signedSlot_total_eq`).

## Main results

* `oballNodeChecks` (one example): for `p < 64` and `i < 32` the node `i` of the panel `p`
  passed its six checks (`NodeChecks p i out` for a number `out`).
* `oballSumsG<g>`, `oballTotalG<g>`, `oballTotalEqG<g>`, `oballTotalSlotG<g>`, `g < 5` (one example
  each): the stored panel sums of the block `g`, their total, its kernel check, and for
  `k < 930` the signed slot `k` of the total is
  `panelSlotSum panelScale 64 (ballBlockOut g) k`.

## Relations

`NodeChecks` (`NodeFacts.lean`); `totalSumNat`, `totalSumInt`, `signedSlot_total_eq`
(`TotalSums.lean`); the theorems `oballPanelChecksP<p>`, `oballPanelPairSumP<p>` of the panel
modules; `BallRule.panelSlotSum`, `panelGramValue_eq_of_totalSlot` (`Exact/BallRule/`).

Used by `oballTotals`, `signedSlot_oballTotals` and
`ballEnclosures_of_abs_inv_rawNorm_sub_one_le` (`Bound.lean`).

## What stays open

Nothing here: the checks of this module are theorems. `Bound.lean` runs the tests of
`TotalTests.lean` on the five totals. Written by `Computation/Exact/generate-odd-ball.py`; do
not edit.
-/

@[expose] public section

-- The kernel checks of this module are elaborated one after the other, so that the module
-- holds the memory of one check at a time.
set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.OddBall

open CAS.Numerics
open NavierStokes.Nonuniqueness.Exact.BallRule (panelSlotSum)

/-- **Every node of the rule with `64` panels passed its six checks**: for `p < 64` and
`i < 32` there is a number `out` with `NodeChecks p i out`. -/
theorem oballNodeChecks : ∀ p < 64, ∀ i < 32, ∃ out, NodeChecks p i out := by
  intro p hp
  interval_cases p
  exacts [
    fun i hi ↦ ⟨_, oballPanelChecksP0 i hi⟩, fun i hi ↦ ⟨_, oballPanelChecksP1 i hi⟩,
    fun i hi ↦ ⟨_, oballPanelChecksP2 i hi⟩, fun i hi ↦ ⟨_, oballPanelChecksP3 i hi⟩,
    fun i hi ↦ ⟨_, oballPanelChecksP4 i hi⟩, fun i hi ↦ ⟨_, oballPanelChecksP5 i hi⟩,
    fun i hi ↦ ⟨_, oballPanelChecksP6 i hi⟩, fun i hi ↦ ⟨_, oballPanelChecksP7 i hi⟩,
    fun i hi ↦ ⟨_, oballPanelChecksP8 i hi⟩, fun i hi ↦ ⟨_, oballPanelChecksP9 i hi⟩,
    fun i hi ↦ ⟨_, oballPanelChecksP10 i hi⟩, fun i hi ↦ ⟨_, oballPanelChecksP11 i hi⟩,
    fun i hi ↦ ⟨_, oballPanelChecksP12 i hi⟩, fun i hi ↦ ⟨_, oballPanelChecksP13 i hi⟩,
    fun i hi ↦ ⟨_, oballPanelChecksP14 i hi⟩, fun i hi ↦ ⟨_, oballPanelChecksP15 i hi⟩,
    fun i hi ↦ ⟨_, oballPanelChecksP16 i hi⟩, fun i hi ↦ ⟨_, oballPanelChecksP17 i hi⟩,
    fun i hi ↦ ⟨_, oballPanelChecksP18 i hi⟩, fun i hi ↦ ⟨_, oballPanelChecksP19 i hi⟩,
    fun i hi ↦ ⟨_, oballPanelChecksP20 i hi⟩, fun i hi ↦ ⟨_, oballPanelChecksP21 i hi⟩,
    fun i hi ↦ ⟨_, oballPanelChecksP22 i hi⟩, fun i hi ↦ ⟨_, oballPanelChecksP23 i hi⟩,
    fun i hi ↦ ⟨_, oballPanelChecksP24 i hi⟩, fun i hi ↦ ⟨_, oballPanelChecksP25 i hi⟩,
    fun i hi ↦ ⟨_, oballPanelChecksP26 i hi⟩, fun i hi ↦ ⟨_, oballPanelChecksP27 i hi⟩,
    fun i hi ↦ ⟨_, oballPanelChecksP28 i hi⟩, fun i hi ↦ ⟨_, oballPanelChecksP29 i hi⟩,
    fun i hi ↦ ⟨_, oballPanelChecksP30 i hi⟩, fun i hi ↦ ⟨_, oballPanelChecksP31 i hi⟩,
    fun i hi ↦ ⟨_, oballPanelChecksP32 i hi⟩, fun i hi ↦ ⟨_, oballPanelChecksP33 i hi⟩,
    fun i hi ↦ ⟨_, oballPanelChecksP34 i hi⟩, fun i hi ↦ ⟨_, oballPanelChecksP35 i hi⟩,
    fun i hi ↦ ⟨_, oballPanelChecksP36 i hi⟩, fun i hi ↦ ⟨_, oballPanelChecksP37 i hi⟩,
    fun i hi ↦ ⟨_, oballPanelChecksP38 i hi⟩, fun i hi ↦ ⟨_, oballPanelChecksP39 i hi⟩,
    fun i hi ↦ ⟨_, oballPanelChecksP40 i hi⟩, fun i hi ↦ ⟨_, oballPanelChecksP41 i hi⟩,
    fun i hi ↦ ⟨_, oballPanelChecksP42 i hi⟩, fun i hi ↦ ⟨_, oballPanelChecksP43 i hi⟩,
    fun i hi ↦ ⟨_, oballPanelChecksP44 i hi⟩, fun i hi ↦ ⟨_, oballPanelChecksP45 i hi⟩,
    fun i hi ↦ ⟨_, oballPanelChecksP46 i hi⟩, fun i hi ↦ ⟨_, oballPanelChecksP47 i hi⟩,
    fun i hi ↦ ⟨_, oballPanelChecksP48 i hi⟩, fun i hi ↦ ⟨_, oballPanelChecksP49 i hi⟩,
    fun i hi ↦ ⟨_, oballPanelChecksP50 i hi⟩, fun i hi ↦ ⟨_, oballPanelChecksP51 i hi⟩,
    fun i hi ↦ ⟨_, oballPanelChecksP52 i hi⟩, fun i hi ↦ ⟨_, oballPanelChecksP53 i hi⟩,
    fun i hi ↦ ⟨_, oballPanelChecksP54 i hi⟩, fun i hi ↦ ⟨_, oballPanelChecksP55 i hi⟩,
    fun i hi ↦ ⟨_, oballPanelChecksP56 i hi⟩, fun i hi ↦ ⟨_, oballPanelChecksP57 i hi⟩,
    fun i hi ↦ ⟨_, oballPanelChecksP58 i hi⟩, fun i hi ↦ ⟨_, oballPanelChecksP59 i hi⟩,
    fun i hi ↦ ⟨_, oballPanelChecksP60 i hi⟩, fun i hi ↦ ⟨_, oballPanelChecksP61 i hi⟩,
    fun i hi ↦ ⟨_, oballPanelChecksP62 i hi⟩, fun i hi ↦ ⟨_, oballPanelChecksP63 i hi⟩]

/-- The stored sums of the block `0` of the `64` panels, and `0` for `p ≥ 64`. -/
noncomputable def oballSumsG0 (p : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP0G0, oballPanelSumP1G0, oballPanelSumP2G0, oballPanelSumP3G0,
    oballPanelSumP4G0, oballPanelSumP5G0, oballPanelSumP6G0, oballPanelSumP7G0,
    oballPanelSumP8G0, oballPanelSumP9G0, oballPanelSumP10G0, oballPanelSumP11G0,
    oballPanelSumP12G0, oballPanelSumP13G0, oballPanelSumP14G0, oballPanelSumP15G0,
    oballPanelSumP16G0, oballPanelSumP17G0, oballPanelSumP18G0, oballPanelSumP19G0,
    oballPanelSumP20G0, oballPanelSumP21G0, oballPanelSumP22G0, oballPanelSumP23G0,
    oballPanelSumP24G0, oballPanelSumP25G0, oballPanelSumP26G0, oballPanelSumP27G0,
    oballPanelSumP28G0, oballPanelSumP29G0, oballPanelSumP30G0, oballPanelSumP31G0,
    oballPanelSumP32G0, oballPanelSumP33G0, oballPanelSumP34G0, oballPanelSumP35G0,
    oballPanelSumP36G0, oballPanelSumP37G0, oballPanelSumP38G0, oballPanelSumP39G0,
    oballPanelSumP40G0, oballPanelSumP41G0, oballPanelSumP42G0, oballPanelSumP43G0,
    oballPanelSumP44G0, oballPanelSumP45G0, oballPanelSumP46G0, oballPanelSumP47G0,
    oballPanelSumP48G0, oballPanelSumP49G0, oballPanelSumP50G0, oballPanelSumP51G0,
    oballPanelSumP52G0, oballPanelSumP53G0, oballPanelSumP54G0, oballPanelSumP55G0,
    oballPanelSumP56G0, oballPanelSumP57G0, oballPanelSumP58G0, oballPanelSumP59G0,
    oballPanelSumP60G0, oballPanelSumP61G0, oballPanelSumP62G0, oballPanelSumP63G0] p 0

/-- The total of the block `0`: the sum of its `64` stored panel sums, with one bias, computed
by the kernel's evaluator. -/
noncomputable def oballTotalG0 : ℕ := kernel_nat% (totalSumNat oballSumsG0)

/-- The literal of the total of the block `0` is the total of the stored panel sums
(`totalSumInt`), by a second kernel run. -/
theorem oballTotalEqG0 : (oballTotalG0 : ℤ) = totalSumInt oballSumsG0 := by
  cega [fast]

/-- **The slots of the total of the block `0`**: for `k < 930` the signed slot `k` is the sum
over the `2048` nodes of the slot `k` of the outputs of the block with the scaled integer
weights. -/
theorem oballTotalSlotG0 : ∀ k < 930,
    signedSlot 256 k oballTotalG0 = panelSlotSum panelScale 64 (ballBlockOut 0) k := by
  intro k hk
  refine signedSlot_total_eq 0 (sums := oballSumsG0) (fun p hp ↦ ?_) oballTotalEqG0 hk
  interval_cases p
  exacts [
    oballPanelPairSumP0 0 (by norm_num), oballPanelPairSumP1 0 (by norm_num),
    oballPanelPairSumP2 0 (by norm_num), oballPanelPairSumP3 0 (by norm_num),
    oballPanelPairSumP4 0 (by norm_num), oballPanelPairSumP5 0 (by norm_num),
    oballPanelPairSumP6 0 (by norm_num), oballPanelPairSumP7 0 (by norm_num),
    oballPanelPairSumP8 0 (by norm_num), oballPanelPairSumP9 0 (by norm_num),
    oballPanelPairSumP10 0 (by norm_num), oballPanelPairSumP11 0 (by norm_num),
    oballPanelPairSumP12 0 (by norm_num), oballPanelPairSumP13 0 (by norm_num),
    oballPanelPairSumP14 0 (by norm_num), oballPanelPairSumP15 0 (by norm_num),
    oballPanelPairSumP16 0 (by norm_num), oballPanelPairSumP17 0 (by norm_num),
    oballPanelPairSumP18 0 (by norm_num), oballPanelPairSumP19 0 (by norm_num),
    oballPanelPairSumP20 0 (by norm_num), oballPanelPairSumP21 0 (by norm_num),
    oballPanelPairSumP22 0 (by norm_num), oballPanelPairSumP23 0 (by norm_num),
    oballPanelPairSumP24 0 (by norm_num), oballPanelPairSumP25 0 (by norm_num),
    oballPanelPairSumP26 0 (by norm_num), oballPanelPairSumP27 0 (by norm_num),
    oballPanelPairSumP28 0 (by norm_num), oballPanelPairSumP29 0 (by norm_num),
    oballPanelPairSumP30 0 (by norm_num), oballPanelPairSumP31 0 (by norm_num),
    oballPanelPairSumP32 0 (by norm_num), oballPanelPairSumP33 0 (by norm_num),
    oballPanelPairSumP34 0 (by norm_num), oballPanelPairSumP35 0 (by norm_num),
    oballPanelPairSumP36 0 (by norm_num), oballPanelPairSumP37 0 (by norm_num),
    oballPanelPairSumP38 0 (by norm_num), oballPanelPairSumP39 0 (by norm_num),
    oballPanelPairSumP40 0 (by norm_num), oballPanelPairSumP41 0 (by norm_num),
    oballPanelPairSumP42 0 (by norm_num), oballPanelPairSumP43 0 (by norm_num),
    oballPanelPairSumP44 0 (by norm_num), oballPanelPairSumP45 0 (by norm_num),
    oballPanelPairSumP46 0 (by norm_num), oballPanelPairSumP47 0 (by norm_num),
    oballPanelPairSumP48 0 (by norm_num), oballPanelPairSumP49 0 (by norm_num),
    oballPanelPairSumP50 0 (by norm_num), oballPanelPairSumP51 0 (by norm_num),
    oballPanelPairSumP52 0 (by norm_num), oballPanelPairSumP53 0 (by norm_num),
    oballPanelPairSumP54 0 (by norm_num), oballPanelPairSumP55 0 (by norm_num),
    oballPanelPairSumP56 0 (by norm_num), oballPanelPairSumP57 0 (by norm_num),
    oballPanelPairSumP58 0 (by norm_num), oballPanelPairSumP59 0 (by norm_num),
    oballPanelPairSumP60 0 (by norm_num), oballPanelPairSumP61 0 (by norm_num),
    oballPanelPairSumP62 0 (by norm_num), oballPanelPairSumP63 0 (by norm_num)]

/-- The stored sums of the block `1` of the `64` panels, and `0` for `p ≥ 64`. -/
noncomputable def oballSumsG1 (p : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP0G1, oballPanelSumP1G1, oballPanelSumP2G1, oballPanelSumP3G1,
    oballPanelSumP4G1, oballPanelSumP5G1, oballPanelSumP6G1, oballPanelSumP7G1,
    oballPanelSumP8G1, oballPanelSumP9G1, oballPanelSumP10G1, oballPanelSumP11G1,
    oballPanelSumP12G1, oballPanelSumP13G1, oballPanelSumP14G1, oballPanelSumP15G1,
    oballPanelSumP16G1, oballPanelSumP17G1, oballPanelSumP18G1, oballPanelSumP19G1,
    oballPanelSumP20G1, oballPanelSumP21G1, oballPanelSumP22G1, oballPanelSumP23G1,
    oballPanelSumP24G1, oballPanelSumP25G1, oballPanelSumP26G1, oballPanelSumP27G1,
    oballPanelSumP28G1, oballPanelSumP29G1, oballPanelSumP30G1, oballPanelSumP31G1,
    oballPanelSumP32G1, oballPanelSumP33G1, oballPanelSumP34G1, oballPanelSumP35G1,
    oballPanelSumP36G1, oballPanelSumP37G1, oballPanelSumP38G1, oballPanelSumP39G1,
    oballPanelSumP40G1, oballPanelSumP41G1, oballPanelSumP42G1, oballPanelSumP43G1,
    oballPanelSumP44G1, oballPanelSumP45G1, oballPanelSumP46G1, oballPanelSumP47G1,
    oballPanelSumP48G1, oballPanelSumP49G1, oballPanelSumP50G1, oballPanelSumP51G1,
    oballPanelSumP52G1, oballPanelSumP53G1, oballPanelSumP54G1, oballPanelSumP55G1,
    oballPanelSumP56G1, oballPanelSumP57G1, oballPanelSumP58G1, oballPanelSumP59G1,
    oballPanelSumP60G1, oballPanelSumP61G1, oballPanelSumP62G1, oballPanelSumP63G1] p 0

/-- The total of the block `1`: the sum of its `64` stored panel sums, with one bias, computed
by the kernel's evaluator. -/
noncomputable def oballTotalG1 : ℕ := kernel_nat% (totalSumNat oballSumsG1)

/-- The literal of the total of the block `1` is the total of the stored panel sums
(`totalSumInt`), by a second kernel run. -/
theorem oballTotalEqG1 : (oballTotalG1 : ℤ) = totalSumInt oballSumsG1 := by
  cega [fast]

/-- **The slots of the total of the block `1`**: for `k < 930` the signed slot `k` is the sum
over the `2048` nodes of the slot `k` of the outputs of the block with the scaled integer
weights. -/
theorem oballTotalSlotG1 : ∀ k < 930,
    signedSlot 256 k oballTotalG1 = panelSlotSum panelScale 64 (ballBlockOut 1) k := by
  intro k hk
  refine signedSlot_total_eq 1 (sums := oballSumsG1) (fun p hp ↦ ?_) oballTotalEqG1 hk
  interval_cases p
  exacts [
    oballPanelPairSumP0 1 (by norm_num), oballPanelPairSumP1 1 (by norm_num),
    oballPanelPairSumP2 1 (by norm_num), oballPanelPairSumP3 1 (by norm_num),
    oballPanelPairSumP4 1 (by norm_num), oballPanelPairSumP5 1 (by norm_num),
    oballPanelPairSumP6 1 (by norm_num), oballPanelPairSumP7 1 (by norm_num),
    oballPanelPairSumP8 1 (by norm_num), oballPanelPairSumP9 1 (by norm_num),
    oballPanelPairSumP10 1 (by norm_num), oballPanelPairSumP11 1 (by norm_num),
    oballPanelPairSumP12 1 (by norm_num), oballPanelPairSumP13 1 (by norm_num),
    oballPanelPairSumP14 1 (by norm_num), oballPanelPairSumP15 1 (by norm_num),
    oballPanelPairSumP16 1 (by norm_num), oballPanelPairSumP17 1 (by norm_num),
    oballPanelPairSumP18 1 (by norm_num), oballPanelPairSumP19 1 (by norm_num),
    oballPanelPairSumP20 1 (by norm_num), oballPanelPairSumP21 1 (by norm_num),
    oballPanelPairSumP22 1 (by norm_num), oballPanelPairSumP23 1 (by norm_num),
    oballPanelPairSumP24 1 (by norm_num), oballPanelPairSumP25 1 (by norm_num),
    oballPanelPairSumP26 1 (by norm_num), oballPanelPairSumP27 1 (by norm_num),
    oballPanelPairSumP28 1 (by norm_num), oballPanelPairSumP29 1 (by norm_num),
    oballPanelPairSumP30 1 (by norm_num), oballPanelPairSumP31 1 (by norm_num),
    oballPanelPairSumP32 1 (by norm_num), oballPanelPairSumP33 1 (by norm_num),
    oballPanelPairSumP34 1 (by norm_num), oballPanelPairSumP35 1 (by norm_num),
    oballPanelPairSumP36 1 (by norm_num), oballPanelPairSumP37 1 (by norm_num),
    oballPanelPairSumP38 1 (by norm_num), oballPanelPairSumP39 1 (by norm_num),
    oballPanelPairSumP40 1 (by norm_num), oballPanelPairSumP41 1 (by norm_num),
    oballPanelPairSumP42 1 (by norm_num), oballPanelPairSumP43 1 (by norm_num),
    oballPanelPairSumP44 1 (by norm_num), oballPanelPairSumP45 1 (by norm_num),
    oballPanelPairSumP46 1 (by norm_num), oballPanelPairSumP47 1 (by norm_num),
    oballPanelPairSumP48 1 (by norm_num), oballPanelPairSumP49 1 (by norm_num),
    oballPanelPairSumP50 1 (by norm_num), oballPanelPairSumP51 1 (by norm_num),
    oballPanelPairSumP52 1 (by norm_num), oballPanelPairSumP53 1 (by norm_num),
    oballPanelPairSumP54 1 (by norm_num), oballPanelPairSumP55 1 (by norm_num),
    oballPanelPairSumP56 1 (by norm_num), oballPanelPairSumP57 1 (by norm_num),
    oballPanelPairSumP58 1 (by norm_num), oballPanelPairSumP59 1 (by norm_num),
    oballPanelPairSumP60 1 (by norm_num), oballPanelPairSumP61 1 (by norm_num),
    oballPanelPairSumP62 1 (by norm_num), oballPanelPairSumP63 1 (by norm_num)]

/-- The stored sums of the block `2` of the `64` panels, and `0` for `p ≥ 64`. -/
noncomputable def oballSumsG2 (p : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP0G2, oballPanelSumP1G2, oballPanelSumP2G2, oballPanelSumP3G2,
    oballPanelSumP4G2, oballPanelSumP5G2, oballPanelSumP6G2, oballPanelSumP7G2,
    oballPanelSumP8G2, oballPanelSumP9G2, oballPanelSumP10G2, oballPanelSumP11G2,
    oballPanelSumP12G2, oballPanelSumP13G2, oballPanelSumP14G2, oballPanelSumP15G2,
    oballPanelSumP16G2, oballPanelSumP17G2, oballPanelSumP18G2, oballPanelSumP19G2,
    oballPanelSumP20G2, oballPanelSumP21G2, oballPanelSumP22G2, oballPanelSumP23G2,
    oballPanelSumP24G2, oballPanelSumP25G2, oballPanelSumP26G2, oballPanelSumP27G2,
    oballPanelSumP28G2, oballPanelSumP29G2, oballPanelSumP30G2, oballPanelSumP31G2,
    oballPanelSumP32G2, oballPanelSumP33G2, oballPanelSumP34G2, oballPanelSumP35G2,
    oballPanelSumP36G2, oballPanelSumP37G2, oballPanelSumP38G2, oballPanelSumP39G2,
    oballPanelSumP40G2, oballPanelSumP41G2, oballPanelSumP42G2, oballPanelSumP43G2,
    oballPanelSumP44G2, oballPanelSumP45G2, oballPanelSumP46G2, oballPanelSumP47G2,
    oballPanelSumP48G2, oballPanelSumP49G2, oballPanelSumP50G2, oballPanelSumP51G2,
    oballPanelSumP52G2, oballPanelSumP53G2, oballPanelSumP54G2, oballPanelSumP55G2,
    oballPanelSumP56G2, oballPanelSumP57G2, oballPanelSumP58G2, oballPanelSumP59G2,
    oballPanelSumP60G2, oballPanelSumP61G2, oballPanelSumP62G2, oballPanelSumP63G2] p 0

/-- The total of the block `2`: the sum of its `64` stored panel sums, with one bias, computed
by the kernel's evaluator. -/
noncomputable def oballTotalG2 : ℕ := kernel_nat% (totalSumNat oballSumsG2)

/-- The literal of the total of the block `2` is the total of the stored panel sums
(`totalSumInt`), by a second kernel run. -/
theorem oballTotalEqG2 : (oballTotalG2 : ℤ) = totalSumInt oballSumsG2 := by
  cega [fast]

/-- **The slots of the total of the block `2`**: for `k < 930` the signed slot `k` is the sum
over the `2048` nodes of the slot `k` of the outputs of the block with the scaled integer
weights. -/
theorem oballTotalSlotG2 : ∀ k < 930,
    signedSlot 256 k oballTotalG2 = panelSlotSum panelScale 64 (ballBlockOut 2) k := by
  intro k hk
  refine signedSlot_total_eq 2 (sums := oballSumsG2) (fun p hp ↦ ?_) oballTotalEqG2 hk
  interval_cases p
  exacts [
    oballPanelPairSumP0 2 (by norm_num), oballPanelPairSumP1 2 (by norm_num),
    oballPanelPairSumP2 2 (by norm_num), oballPanelPairSumP3 2 (by norm_num),
    oballPanelPairSumP4 2 (by norm_num), oballPanelPairSumP5 2 (by norm_num),
    oballPanelPairSumP6 2 (by norm_num), oballPanelPairSumP7 2 (by norm_num),
    oballPanelPairSumP8 2 (by norm_num), oballPanelPairSumP9 2 (by norm_num),
    oballPanelPairSumP10 2 (by norm_num), oballPanelPairSumP11 2 (by norm_num),
    oballPanelPairSumP12 2 (by norm_num), oballPanelPairSumP13 2 (by norm_num),
    oballPanelPairSumP14 2 (by norm_num), oballPanelPairSumP15 2 (by norm_num),
    oballPanelPairSumP16 2 (by norm_num), oballPanelPairSumP17 2 (by norm_num),
    oballPanelPairSumP18 2 (by norm_num), oballPanelPairSumP19 2 (by norm_num),
    oballPanelPairSumP20 2 (by norm_num), oballPanelPairSumP21 2 (by norm_num),
    oballPanelPairSumP22 2 (by norm_num), oballPanelPairSumP23 2 (by norm_num),
    oballPanelPairSumP24 2 (by norm_num), oballPanelPairSumP25 2 (by norm_num),
    oballPanelPairSumP26 2 (by norm_num), oballPanelPairSumP27 2 (by norm_num),
    oballPanelPairSumP28 2 (by norm_num), oballPanelPairSumP29 2 (by norm_num),
    oballPanelPairSumP30 2 (by norm_num), oballPanelPairSumP31 2 (by norm_num),
    oballPanelPairSumP32 2 (by norm_num), oballPanelPairSumP33 2 (by norm_num),
    oballPanelPairSumP34 2 (by norm_num), oballPanelPairSumP35 2 (by norm_num),
    oballPanelPairSumP36 2 (by norm_num), oballPanelPairSumP37 2 (by norm_num),
    oballPanelPairSumP38 2 (by norm_num), oballPanelPairSumP39 2 (by norm_num),
    oballPanelPairSumP40 2 (by norm_num), oballPanelPairSumP41 2 (by norm_num),
    oballPanelPairSumP42 2 (by norm_num), oballPanelPairSumP43 2 (by norm_num),
    oballPanelPairSumP44 2 (by norm_num), oballPanelPairSumP45 2 (by norm_num),
    oballPanelPairSumP46 2 (by norm_num), oballPanelPairSumP47 2 (by norm_num),
    oballPanelPairSumP48 2 (by norm_num), oballPanelPairSumP49 2 (by norm_num),
    oballPanelPairSumP50 2 (by norm_num), oballPanelPairSumP51 2 (by norm_num),
    oballPanelPairSumP52 2 (by norm_num), oballPanelPairSumP53 2 (by norm_num),
    oballPanelPairSumP54 2 (by norm_num), oballPanelPairSumP55 2 (by norm_num),
    oballPanelPairSumP56 2 (by norm_num), oballPanelPairSumP57 2 (by norm_num),
    oballPanelPairSumP58 2 (by norm_num), oballPanelPairSumP59 2 (by norm_num),
    oballPanelPairSumP60 2 (by norm_num), oballPanelPairSumP61 2 (by norm_num),
    oballPanelPairSumP62 2 (by norm_num), oballPanelPairSumP63 2 (by norm_num)]

/-- The stored sums of the block `3` of the `64` panels, and `0` for `p ≥ 64`. -/
noncomputable def oballSumsG3 (p : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP0G3, oballPanelSumP1G3, oballPanelSumP2G3, oballPanelSumP3G3,
    oballPanelSumP4G3, oballPanelSumP5G3, oballPanelSumP6G3, oballPanelSumP7G3,
    oballPanelSumP8G3, oballPanelSumP9G3, oballPanelSumP10G3, oballPanelSumP11G3,
    oballPanelSumP12G3, oballPanelSumP13G3, oballPanelSumP14G3, oballPanelSumP15G3,
    oballPanelSumP16G3, oballPanelSumP17G3, oballPanelSumP18G3, oballPanelSumP19G3,
    oballPanelSumP20G3, oballPanelSumP21G3, oballPanelSumP22G3, oballPanelSumP23G3,
    oballPanelSumP24G3, oballPanelSumP25G3, oballPanelSumP26G3, oballPanelSumP27G3,
    oballPanelSumP28G3, oballPanelSumP29G3, oballPanelSumP30G3, oballPanelSumP31G3,
    oballPanelSumP32G3, oballPanelSumP33G3, oballPanelSumP34G3, oballPanelSumP35G3,
    oballPanelSumP36G3, oballPanelSumP37G3, oballPanelSumP38G3, oballPanelSumP39G3,
    oballPanelSumP40G3, oballPanelSumP41G3, oballPanelSumP42G3, oballPanelSumP43G3,
    oballPanelSumP44G3, oballPanelSumP45G3, oballPanelSumP46G3, oballPanelSumP47G3,
    oballPanelSumP48G3, oballPanelSumP49G3, oballPanelSumP50G3, oballPanelSumP51G3,
    oballPanelSumP52G3, oballPanelSumP53G3, oballPanelSumP54G3, oballPanelSumP55G3,
    oballPanelSumP56G3, oballPanelSumP57G3, oballPanelSumP58G3, oballPanelSumP59G3,
    oballPanelSumP60G3, oballPanelSumP61G3, oballPanelSumP62G3, oballPanelSumP63G3] p 0

/-- The total of the block `3`: the sum of its `64` stored panel sums, with one bias, computed
by the kernel's evaluator. -/
noncomputable def oballTotalG3 : ℕ := kernel_nat% (totalSumNat oballSumsG3)

/-- The literal of the total of the block `3` is the total of the stored panel sums
(`totalSumInt`), by a second kernel run. -/
theorem oballTotalEqG3 : (oballTotalG3 : ℤ) = totalSumInt oballSumsG3 := by
  cega [fast]

/-- **The slots of the total of the block `3`**: for `k < 930` the signed slot `k` is the sum
over the `2048` nodes of the slot `k` of the outputs of the block with the scaled integer
weights. -/
theorem oballTotalSlotG3 : ∀ k < 930,
    signedSlot 256 k oballTotalG3 = panelSlotSum panelScale 64 (ballBlockOut 3) k := by
  intro k hk
  refine signedSlot_total_eq 3 (sums := oballSumsG3) (fun p hp ↦ ?_) oballTotalEqG3 hk
  interval_cases p
  exacts [
    oballPanelPairSumP0 3 (by norm_num), oballPanelPairSumP1 3 (by norm_num),
    oballPanelPairSumP2 3 (by norm_num), oballPanelPairSumP3 3 (by norm_num),
    oballPanelPairSumP4 3 (by norm_num), oballPanelPairSumP5 3 (by norm_num),
    oballPanelPairSumP6 3 (by norm_num), oballPanelPairSumP7 3 (by norm_num),
    oballPanelPairSumP8 3 (by norm_num), oballPanelPairSumP9 3 (by norm_num),
    oballPanelPairSumP10 3 (by norm_num), oballPanelPairSumP11 3 (by norm_num),
    oballPanelPairSumP12 3 (by norm_num), oballPanelPairSumP13 3 (by norm_num),
    oballPanelPairSumP14 3 (by norm_num), oballPanelPairSumP15 3 (by norm_num),
    oballPanelPairSumP16 3 (by norm_num), oballPanelPairSumP17 3 (by norm_num),
    oballPanelPairSumP18 3 (by norm_num), oballPanelPairSumP19 3 (by norm_num),
    oballPanelPairSumP20 3 (by norm_num), oballPanelPairSumP21 3 (by norm_num),
    oballPanelPairSumP22 3 (by norm_num), oballPanelPairSumP23 3 (by norm_num),
    oballPanelPairSumP24 3 (by norm_num), oballPanelPairSumP25 3 (by norm_num),
    oballPanelPairSumP26 3 (by norm_num), oballPanelPairSumP27 3 (by norm_num),
    oballPanelPairSumP28 3 (by norm_num), oballPanelPairSumP29 3 (by norm_num),
    oballPanelPairSumP30 3 (by norm_num), oballPanelPairSumP31 3 (by norm_num),
    oballPanelPairSumP32 3 (by norm_num), oballPanelPairSumP33 3 (by norm_num),
    oballPanelPairSumP34 3 (by norm_num), oballPanelPairSumP35 3 (by norm_num),
    oballPanelPairSumP36 3 (by norm_num), oballPanelPairSumP37 3 (by norm_num),
    oballPanelPairSumP38 3 (by norm_num), oballPanelPairSumP39 3 (by norm_num),
    oballPanelPairSumP40 3 (by norm_num), oballPanelPairSumP41 3 (by norm_num),
    oballPanelPairSumP42 3 (by norm_num), oballPanelPairSumP43 3 (by norm_num),
    oballPanelPairSumP44 3 (by norm_num), oballPanelPairSumP45 3 (by norm_num),
    oballPanelPairSumP46 3 (by norm_num), oballPanelPairSumP47 3 (by norm_num),
    oballPanelPairSumP48 3 (by norm_num), oballPanelPairSumP49 3 (by norm_num),
    oballPanelPairSumP50 3 (by norm_num), oballPanelPairSumP51 3 (by norm_num),
    oballPanelPairSumP52 3 (by norm_num), oballPanelPairSumP53 3 (by norm_num),
    oballPanelPairSumP54 3 (by norm_num), oballPanelPairSumP55 3 (by norm_num),
    oballPanelPairSumP56 3 (by norm_num), oballPanelPairSumP57 3 (by norm_num),
    oballPanelPairSumP58 3 (by norm_num), oballPanelPairSumP59 3 (by norm_num),
    oballPanelPairSumP60 3 (by norm_num), oballPanelPairSumP61 3 (by norm_num),
    oballPanelPairSumP62 3 (by norm_num), oballPanelPairSumP63 3 (by norm_num)]

/-- The stored sums of the block `4` of the `64` panels, and `0` for `p ≥ 64`. -/
noncomputable def oballSumsG4 (p : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP0G4, oballPanelSumP1G4, oballPanelSumP2G4, oballPanelSumP3G4,
    oballPanelSumP4G4, oballPanelSumP5G4, oballPanelSumP6G4, oballPanelSumP7G4,
    oballPanelSumP8G4, oballPanelSumP9G4, oballPanelSumP10G4, oballPanelSumP11G4,
    oballPanelSumP12G4, oballPanelSumP13G4, oballPanelSumP14G4, oballPanelSumP15G4,
    oballPanelSumP16G4, oballPanelSumP17G4, oballPanelSumP18G4, oballPanelSumP19G4,
    oballPanelSumP20G4, oballPanelSumP21G4, oballPanelSumP22G4, oballPanelSumP23G4,
    oballPanelSumP24G4, oballPanelSumP25G4, oballPanelSumP26G4, oballPanelSumP27G4,
    oballPanelSumP28G4, oballPanelSumP29G4, oballPanelSumP30G4, oballPanelSumP31G4,
    oballPanelSumP32G4, oballPanelSumP33G4, oballPanelSumP34G4, oballPanelSumP35G4,
    oballPanelSumP36G4, oballPanelSumP37G4, oballPanelSumP38G4, oballPanelSumP39G4,
    oballPanelSumP40G4, oballPanelSumP41G4, oballPanelSumP42G4, oballPanelSumP43G4,
    oballPanelSumP44G4, oballPanelSumP45G4, oballPanelSumP46G4, oballPanelSumP47G4,
    oballPanelSumP48G4, oballPanelSumP49G4, oballPanelSumP50G4, oballPanelSumP51G4,
    oballPanelSumP52G4, oballPanelSumP53G4, oballPanelSumP54G4, oballPanelSumP55G4,
    oballPanelSumP56G4, oballPanelSumP57G4, oballPanelSumP58G4, oballPanelSumP59G4,
    oballPanelSumP60G4, oballPanelSumP61G4, oballPanelSumP62G4, oballPanelSumP63G4] p 0

/-- The total of the block `4`: the sum of its `64` stored panel sums, with one bias, computed
by the kernel's evaluator. -/
noncomputable def oballTotalG4 : ℕ := kernel_nat% (totalSumNat oballSumsG4)

/-- The literal of the total of the block `4` is the total of the stored panel sums
(`totalSumInt`), by a second kernel run. -/
theorem oballTotalEqG4 : (oballTotalG4 : ℤ) = totalSumInt oballSumsG4 := by
  cega [fast]

/-- **The slots of the total of the block `4`**: for `k < 930` the signed slot `k` is the sum
over the `2048` nodes of the slot `k` of the outputs of the block with the scaled integer
weights. -/
theorem oballTotalSlotG4 : ∀ k < 930,
    signedSlot 256 k oballTotalG4 = panelSlotSum panelScale 64 (ballBlockOut 4) k := by
  intro k hk
  refine signedSlot_total_eq 4 (sums := oballSumsG4) (fun p hp ↦ ?_) oballTotalEqG4 hk
  interval_cases p
  exacts [
    oballPanelPairSumP0 4 (by norm_num), oballPanelPairSumP1 4 (by norm_num),
    oballPanelPairSumP2 4 (by norm_num), oballPanelPairSumP3 4 (by norm_num),
    oballPanelPairSumP4 4 (by norm_num), oballPanelPairSumP5 4 (by norm_num),
    oballPanelPairSumP6 4 (by norm_num), oballPanelPairSumP7 4 (by norm_num),
    oballPanelPairSumP8 4 (by norm_num), oballPanelPairSumP9 4 (by norm_num),
    oballPanelPairSumP10 4 (by norm_num), oballPanelPairSumP11 4 (by norm_num),
    oballPanelPairSumP12 4 (by norm_num), oballPanelPairSumP13 4 (by norm_num),
    oballPanelPairSumP14 4 (by norm_num), oballPanelPairSumP15 4 (by norm_num),
    oballPanelPairSumP16 4 (by norm_num), oballPanelPairSumP17 4 (by norm_num),
    oballPanelPairSumP18 4 (by norm_num), oballPanelPairSumP19 4 (by norm_num),
    oballPanelPairSumP20 4 (by norm_num), oballPanelPairSumP21 4 (by norm_num),
    oballPanelPairSumP22 4 (by norm_num), oballPanelPairSumP23 4 (by norm_num),
    oballPanelPairSumP24 4 (by norm_num), oballPanelPairSumP25 4 (by norm_num),
    oballPanelPairSumP26 4 (by norm_num), oballPanelPairSumP27 4 (by norm_num),
    oballPanelPairSumP28 4 (by norm_num), oballPanelPairSumP29 4 (by norm_num),
    oballPanelPairSumP30 4 (by norm_num), oballPanelPairSumP31 4 (by norm_num),
    oballPanelPairSumP32 4 (by norm_num), oballPanelPairSumP33 4 (by norm_num),
    oballPanelPairSumP34 4 (by norm_num), oballPanelPairSumP35 4 (by norm_num),
    oballPanelPairSumP36 4 (by norm_num), oballPanelPairSumP37 4 (by norm_num),
    oballPanelPairSumP38 4 (by norm_num), oballPanelPairSumP39 4 (by norm_num),
    oballPanelPairSumP40 4 (by norm_num), oballPanelPairSumP41 4 (by norm_num),
    oballPanelPairSumP42 4 (by norm_num), oballPanelPairSumP43 4 (by norm_num),
    oballPanelPairSumP44 4 (by norm_num), oballPanelPairSumP45 4 (by norm_num),
    oballPanelPairSumP46 4 (by norm_num), oballPanelPairSumP47 4 (by norm_num),
    oballPanelPairSumP48 4 (by norm_num), oballPanelPairSumP49 4 (by norm_num),
    oballPanelPairSumP50 4 (by norm_num), oballPanelPairSumP51 4 (by norm_num),
    oballPanelPairSumP52 4 (by norm_num), oballPanelPairSumP53 4 (by norm_num),
    oballPanelPairSumP54 4 (by norm_num), oballPanelPairSumP55 4 (by norm_num),
    oballPanelPairSumP56 4 (by norm_num), oballPanelPairSumP57 4 (by norm_num),
    oballPanelPairSumP58 4 (by norm_num), oballPanelPairSumP59 4 (by norm_num),
    oballPanelPairSumP60 4 (by norm_num), oballPanelPairSumP61 4 (by norm_num),
    oballPanelPairSumP62 4 (by norm_num), oballPanelPairSumP63 4 (by norm_num)]

end NavierStokes.Nonuniqueness.Exact.OddBall
