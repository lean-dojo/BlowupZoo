/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P63Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P63Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P63Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P63Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P63Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P63Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P63Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P63Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `63`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `63` pass its six checks, and what are the weighted sums of the
outputs of its nodes?

## The idea

The eight node modules of the panel prove the six checks of each of its `32` nodes against
literals. The six theorems of a node give the proposition `NodeChecks`: the output of the node,
as a program of the node, is the stored literal, the flags of its five blocks are `1`, the
unscaled entry rows fit `56` bits, and the table rows of its five groups pass their checks.
The `32` literals are collected in one function of the node. For each of the five blocks the
pair rows of the `32` nodes, widened and multiplied by the scaled integer weights of the
nodes, are added by the kernel's evaluator and stored with their bias as a literal, which a
second kernel run checks.

## Main results

* `oballPanelOutP63` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP63` (one example): `NodeChecks 63 i (oballPanelOutP63 i)` for `i < 32`.
* `oballPanelSumP63G<g>`, `oballPanelSumEqP63G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP63`, `oballPanelPairSumP63` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 63` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 63` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP63N<i>G<g>`,
`oballOutputP63N<i>` of the node modules `P63Q0.lean` to `P63Q7.lean`; SymLean's
`kernel_nat%` (staged) and `cega`.

Used by `oballNodeChecks`, `oballSumsG<g>` and `oballTotalSlotG<g>` (`Totals.lean`).

## What stays open

Nothing here: the checks of this module are theorems. `Totals.lean` adds up the sums of the
`64` panels. Written by `Computation/Exact/generate-odd-ball.py`; do not edit.
-/

@[expose] public section

-- The kernel checks of this module are elaborated one after the other, so that the module
-- holds the memory of one check at a time.
set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.OddBall

open CAS.Numerics
open NavierStokes.Nonuniqueness.Exact.BallRule (panelPairSum)

/-- The stored outputs of the five blocks at the node `i` of panel `63`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP63 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP63N0, oballOutP63N1, oballOutP63N2, oballOutP63N3, oballOutP63N4,
    oballOutP63N5, oballOutP63N6, oballOutP63N7, oballOutP63N8, oballOutP63N9,
    oballOutP63N10, oballOutP63N11, oballOutP63N12, oballOutP63N13, oballOutP63N14,
    oballOutP63N15, oballOutP63N16, oballOutP63N17, oballOutP63N18, oballOutP63N19,
    oballOutP63N20, oballOutP63N21, oballOutP63N22, oballOutP63N23, oballOutP63N24,
    oballOutP63N25, oballOutP63N26, oballOutP63N27, oballOutP63N28, oballOutP63N29,
    oballOutP63N30, oballOutP63N31] i 0

/-- **Every node of panel `63` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP63 : ∀ i < 32, NodeChecks 63 i (oballPanelOutP63 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 63) rfl oballGroupP63N0G0 oballGroupP63N0G1 oballGroupP63N0G2
      oballGroupP63N0G3 oballGroupP63N0G4 oballOutputP63N0,
    nodeChecks_of_five (s := nodeShift 63) rfl oballGroupP63N1G0 oballGroupP63N1G1 oballGroupP63N1G2
      oballGroupP63N1G3 oballGroupP63N1G4 oballOutputP63N1,
    nodeChecks_of_five (s := nodeShift 63) rfl oballGroupP63N2G0 oballGroupP63N2G1 oballGroupP63N2G2
      oballGroupP63N2G3 oballGroupP63N2G4 oballOutputP63N2,
    nodeChecks_of_five (s := nodeShift 63) rfl oballGroupP63N3G0 oballGroupP63N3G1 oballGroupP63N3G2
      oballGroupP63N3G3 oballGroupP63N3G4 oballOutputP63N3,
    nodeChecks_of_five (s := nodeShift 63) rfl oballGroupP63N4G0 oballGroupP63N4G1 oballGroupP63N4G2
      oballGroupP63N4G3 oballGroupP63N4G4 oballOutputP63N4,
    nodeChecks_of_five (s := nodeShift 63) rfl oballGroupP63N5G0 oballGroupP63N5G1 oballGroupP63N5G2
      oballGroupP63N5G3 oballGroupP63N5G4 oballOutputP63N5,
    nodeChecks_of_five (s := nodeShift 63) rfl oballGroupP63N6G0 oballGroupP63N6G1 oballGroupP63N6G2
      oballGroupP63N6G3 oballGroupP63N6G4 oballOutputP63N6,
    nodeChecks_of_five (s := nodeShift 63) rfl oballGroupP63N7G0 oballGroupP63N7G1 oballGroupP63N7G2
      oballGroupP63N7G3 oballGroupP63N7G4 oballOutputP63N7,
    nodeChecks_of_five (s := nodeShift 63) rfl oballGroupP63N8G0 oballGroupP63N8G1 oballGroupP63N8G2
      oballGroupP63N8G3 oballGroupP63N8G4 oballOutputP63N8,
    nodeChecks_of_five (s := nodeShift 63) rfl oballGroupP63N9G0 oballGroupP63N9G1 oballGroupP63N9G2
      oballGroupP63N9G3 oballGroupP63N9G4 oballOutputP63N9,
    nodeChecks_of_five (s := nodeShift 63) rfl oballGroupP63N10G0 oballGroupP63N10G1
      oballGroupP63N10G2 oballGroupP63N10G3 oballGroupP63N10G4 oballOutputP63N10,
    nodeChecks_of_five (s := nodeShift 63) rfl oballGroupP63N11G0 oballGroupP63N11G1
      oballGroupP63N11G2 oballGroupP63N11G3 oballGroupP63N11G4 oballOutputP63N11,
    nodeChecks_of_five (s := nodeShift 63) rfl oballGroupP63N12G0 oballGroupP63N12G1
      oballGroupP63N12G2 oballGroupP63N12G3 oballGroupP63N12G4 oballOutputP63N12,
    nodeChecks_of_five (s := nodeShift 63) rfl oballGroupP63N13G0 oballGroupP63N13G1
      oballGroupP63N13G2 oballGroupP63N13G3 oballGroupP63N13G4 oballOutputP63N13,
    nodeChecks_of_five (s := nodeShift 63) rfl oballGroupP63N14G0 oballGroupP63N14G1
      oballGroupP63N14G2 oballGroupP63N14G3 oballGroupP63N14G4 oballOutputP63N14,
    nodeChecks_of_five (s := nodeShift 63) rfl oballGroupP63N15G0 oballGroupP63N15G1
      oballGroupP63N15G2 oballGroupP63N15G3 oballGroupP63N15G4 oballOutputP63N15,
    nodeChecks_of_five (s := nodeShift 63) rfl oballGroupP63N16G0 oballGroupP63N16G1
      oballGroupP63N16G2 oballGroupP63N16G3 oballGroupP63N16G4 oballOutputP63N16,
    nodeChecks_of_five (s := nodeShift 63) rfl oballGroupP63N17G0 oballGroupP63N17G1
      oballGroupP63N17G2 oballGroupP63N17G3 oballGroupP63N17G4 oballOutputP63N17,
    nodeChecks_of_five (s := nodeShift 63) rfl oballGroupP63N18G0 oballGroupP63N18G1
      oballGroupP63N18G2 oballGroupP63N18G3 oballGroupP63N18G4 oballOutputP63N18,
    nodeChecks_of_five (s := nodeShift 63) rfl oballGroupP63N19G0 oballGroupP63N19G1
      oballGroupP63N19G2 oballGroupP63N19G3 oballGroupP63N19G4 oballOutputP63N19,
    nodeChecks_of_five (s := nodeShift 63) rfl oballGroupP63N20G0 oballGroupP63N20G1
      oballGroupP63N20G2 oballGroupP63N20G3 oballGroupP63N20G4 oballOutputP63N20,
    nodeChecks_of_five (s := nodeShift 63) rfl oballGroupP63N21G0 oballGroupP63N21G1
      oballGroupP63N21G2 oballGroupP63N21G3 oballGroupP63N21G4 oballOutputP63N21,
    nodeChecks_of_five (s := nodeShift 63) rfl oballGroupP63N22G0 oballGroupP63N22G1
      oballGroupP63N22G2 oballGroupP63N22G3 oballGroupP63N22G4 oballOutputP63N22,
    nodeChecks_of_five (s := nodeShift 63) rfl oballGroupP63N23G0 oballGroupP63N23G1
      oballGroupP63N23G2 oballGroupP63N23G3 oballGroupP63N23G4 oballOutputP63N23,
    nodeChecks_of_five (s := nodeShift 63) rfl oballGroupP63N24G0 oballGroupP63N24G1
      oballGroupP63N24G2 oballGroupP63N24G3 oballGroupP63N24G4 oballOutputP63N24,
    nodeChecks_of_five (s := nodeShift 63) rfl oballGroupP63N25G0 oballGroupP63N25G1
      oballGroupP63N25G2 oballGroupP63N25G3 oballGroupP63N25G4 oballOutputP63N25,
    nodeChecks_of_five (s := nodeShift 63) rfl oballGroupP63N26G0 oballGroupP63N26G1
      oballGroupP63N26G2 oballGroupP63N26G3 oballGroupP63N26G4 oballOutputP63N26,
    nodeChecks_of_five (s := nodeShift 63) rfl oballGroupP63N27G0 oballGroupP63N27G1
      oballGroupP63N27G2 oballGroupP63N27G3 oballGroupP63N27G4 oballOutputP63N27,
    nodeChecks_of_five (s := nodeShift 63) rfl oballGroupP63N28G0 oballGroupP63N28G1
      oballGroupP63N28G2 oballGroupP63N28G3 oballGroupP63N28G4 oballOutputP63N28,
    nodeChecks_of_five (s := nodeShift 63) rfl oballGroupP63N29G0 oballGroupP63N29G1
      oballGroupP63N29G2 oballGroupP63N29G3 oballGroupP63N29G4 oballOutputP63N29,
    nodeChecks_of_five (s := nodeShift 63) rfl oballGroupP63N30G0 oballGroupP63N30G1
      oballGroupP63N30G2 oballGroupP63N30G3 oballGroupP63N30G4 oballOutputP63N30,
    nodeChecks_of_five (s := nodeShift 63) rfl oballGroupP63N31G0 oballGroupP63N31G1
      oballGroupP63N31G2 oballGroupP63N31G3 oballGroupP63N31G4 oballOutputP63N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `63`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP63G0 : ℕ := kernel_nat% (panelSumNat 63 0 oballPanelOutP63)

/-- The literal of the block `0` of panel `63` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP63G0 :
    (oballPanelSumP63G0 : ℤ) = panelSumInt 63 0 oballPanelOutP63 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `63`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP63G1 : ℕ := kernel_nat% (panelSumNat 63 1 oballPanelOutP63)

/-- The literal of the block `1` of panel `63` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP63G1 :
    (oballPanelSumP63G1 : ℤ) = panelSumInt 63 1 oballPanelOutP63 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `63`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP63G2 : ℕ := kernel_nat% (panelSumNat 63 2 oballPanelOutP63)

/-- The literal of the block `2` of panel `63` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP63G2 :
    (oballPanelSumP63G2 : ℤ) = panelSumInt 63 2 oballPanelOutP63 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `63`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP63G3 : ℕ := kernel_nat% (panelSumNat 63 3 oballPanelOutP63)

/-- The literal of the block `3` of panel `63` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP63G3 :
    (oballPanelSumP63G3 : ℤ) = panelSumInt 63 3 oballPanelOutP63 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `63`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP63G4 : ℕ := kernel_nat% (panelSumNat 63 4 oballPanelOutP63)

/-- The literal of the block `4` of panel `63` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP63G4 :
    (oballPanelSumP63G4 : ℤ) = panelSumInt 63 4 oballPanelOutP63 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `63`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP63 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP63G0, oballPanelSumP63G1, oballPanelSumP63G2, oballPanelSumP63G3,
    oballPanelSumP63G4] g 0

/-- **The sums of the rule on panel `63`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 63` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP63 : ∀ g < 5, (oballPanelSumsP63 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 63 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 63 g fun i hi ↦ (oballPanelChecksP63 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP63G0, oballPanelSumEqP63G1, oballPanelSumEqP63G2,
    oballPanelSumEqP63G3, oballPanelSumEqP63G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
