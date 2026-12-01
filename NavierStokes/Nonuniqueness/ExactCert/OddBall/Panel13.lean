/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P13Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P13Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P13Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P13Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P13Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P13Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P13Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P13Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `13`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `13` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP13` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP13` (one example): `NodeChecks 13 i (oballPanelOutP13 i)` for `i < 32`.
* `oballPanelSumP13G<g>`, `oballPanelSumEqP13G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP13`, `oballPanelPairSumP13` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 13` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 13` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP13N<i>G<g>`,
`oballOutputP13N<i>` of the node modules `P13Q0.lean` to `P13Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `13`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP13 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP13N0, oballOutP13N1, oballOutP13N2, oballOutP13N3, oballOutP13N4,
    oballOutP13N5, oballOutP13N6, oballOutP13N7, oballOutP13N8, oballOutP13N9,
    oballOutP13N10, oballOutP13N11, oballOutP13N12, oballOutP13N13, oballOutP13N14,
    oballOutP13N15, oballOutP13N16, oballOutP13N17, oballOutP13N18, oballOutP13N19,
    oballOutP13N20, oballOutP13N21, oballOutP13N22, oballOutP13N23, oballOutP13N24,
    oballOutP13N25, oballOutP13N26, oballOutP13N27, oballOutP13N28, oballOutP13N29,
    oballOutP13N30, oballOutP13N31] i 0

/-- **Every node of panel `13` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP13 : ∀ i < 32, NodeChecks 13 i (oballPanelOutP13 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 13) rfl oballGroupP13N0G0 oballGroupP13N0G1 oballGroupP13N0G2
      oballGroupP13N0G3 oballGroupP13N0G4 oballOutputP13N0,
    nodeChecks_of_five (s := nodeShift 13) rfl oballGroupP13N1G0 oballGroupP13N1G1 oballGroupP13N1G2
      oballGroupP13N1G3 oballGroupP13N1G4 oballOutputP13N1,
    nodeChecks_of_five (s := nodeShift 13) rfl oballGroupP13N2G0 oballGroupP13N2G1 oballGroupP13N2G2
      oballGroupP13N2G3 oballGroupP13N2G4 oballOutputP13N2,
    nodeChecks_of_five (s := nodeShift 13) rfl oballGroupP13N3G0 oballGroupP13N3G1 oballGroupP13N3G2
      oballGroupP13N3G3 oballGroupP13N3G4 oballOutputP13N3,
    nodeChecks_of_five (s := nodeShift 13) rfl oballGroupP13N4G0 oballGroupP13N4G1 oballGroupP13N4G2
      oballGroupP13N4G3 oballGroupP13N4G4 oballOutputP13N4,
    nodeChecks_of_five (s := nodeShift 13) rfl oballGroupP13N5G0 oballGroupP13N5G1 oballGroupP13N5G2
      oballGroupP13N5G3 oballGroupP13N5G4 oballOutputP13N5,
    nodeChecks_of_five (s := nodeShift 13) rfl oballGroupP13N6G0 oballGroupP13N6G1 oballGroupP13N6G2
      oballGroupP13N6G3 oballGroupP13N6G4 oballOutputP13N6,
    nodeChecks_of_five (s := nodeShift 13) rfl oballGroupP13N7G0 oballGroupP13N7G1 oballGroupP13N7G2
      oballGroupP13N7G3 oballGroupP13N7G4 oballOutputP13N7,
    nodeChecks_of_five (s := nodeShift 13) rfl oballGroupP13N8G0 oballGroupP13N8G1 oballGroupP13N8G2
      oballGroupP13N8G3 oballGroupP13N8G4 oballOutputP13N8,
    nodeChecks_of_five (s := nodeShift 13) rfl oballGroupP13N9G0 oballGroupP13N9G1 oballGroupP13N9G2
      oballGroupP13N9G3 oballGroupP13N9G4 oballOutputP13N9,
    nodeChecks_of_five (s := nodeShift 13) rfl oballGroupP13N10G0 oballGroupP13N10G1
      oballGroupP13N10G2 oballGroupP13N10G3 oballGroupP13N10G4 oballOutputP13N10,
    nodeChecks_of_five (s := nodeShift 13) rfl oballGroupP13N11G0 oballGroupP13N11G1
      oballGroupP13N11G2 oballGroupP13N11G3 oballGroupP13N11G4 oballOutputP13N11,
    nodeChecks_of_five (s := nodeShift 13) rfl oballGroupP13N12G0 oballGroupP13N12G1
      oballGroupP13N12G2 oballGroupP13N12G3 oballGroupP13N12G4 oballOutputP13N12,
    nodeChecks_of_five (s := nodeShift 13) rfl oballGroupP13N13G0 oballGroupP13N13G1
      oballGroupP13N13G2 oballGroupP13N13G3 oballGroupP13N13G4 oballOutputP13N13,
    nodeChecks_of_five (s := nodeShift 13) rfl oballGroupP13N14G0 oballGroupP13N14G1
      oballGroupP13N14G2 oballGroupP13N14G3 oballGroupP13N14G4 oballOutputP13N14,
    nodeChecks_of_five (s := nodeShift 13) rfl oballGroupP13N15G0 oballGroupP13N15G1
      oballGroupP13N15G2 oballGroupP13N15G3 oballGroupP13N15G4 oballOutputP13N15,
    nodeChecks_of_five (s := nodeShift 13) rfl oballGroupP13N16G0 oballGroupP13N16G1
      oballGroupP13N16G2 oballGroupP13N16G3 oballGroupP13N16G4 oballOutputP13N16,
    nodeChecks_of_five (s := nodeShift 13) rfl oballGroupP13N17G0 oballGroupP13N17G1
      oballGroupP13N17G2 oballGroupP13N17G3 oballGroupP13N17G4 oballOutputP13N17,
    nodeChecks_of_five (s := nodeShift 13) rfl oballGroupP13N18G0 oballGroupP13N18G1
      oballGroupP13N18G2 oballGroupP13N18G3 oballGroupP13N18G4 oballOutputP13N18,
    nodeChecks_of_five (s := nodeShift 13) rfl oballGroupP13N19G0 oballGroupP13N19G1
      oballGroupP13N19G2 oballGroupP13N19G3 oballGroupP13N19G4 oballOutputP13N19,
    nodeChecks_of_five (s := nodeShift 13) rfl oballGroupP13N20G0 oballGroupP13N20G1
      oballGroupP13N20G2 oballGroupP13N20G3 oballGroupP13N20G4 oballOutputP13N20,
    nodeChecks_of_five (s := nodeShift 13) rfl oballGroupP13N21G0 oballGroupP13N21G1
      oballGroupP13N21G2 oballGroupP13N21G3 oballGroupP13N21G4 oballOutputP13N21,
    nodeChecks_of_five (s := nodeShift 13) rfl oballGroupP13N22G0 oballGroupP13N22G1
      oballGroupP13N22G2 oballGroupP13N22G3 oballGroupP13N22G4 oballOutputP13N22,
    nodeChecks_of_five (s := nodeShift 13) rfl oballGroupP13N23G0 oballGroupP13N23G1
      oballGroupP13N23G2 oballGroupP13N23G3 oballGroupP13N23G4 oballOutputP13N23,
    nodeChecks_of_five (s := nodeShift 13) rfl oballGroupP13N24G0 oballGroupP13N24G1
      oballGroupP13N24G2 oballGroupP13N24G3 oballGroupP13N24G4 oballOutputP13N24,
    nodeChecks_of_five (s := nodeShift 13) rfl oballGroupP13N25G0 oballGroupP13N25G1
      oballGroupP13N25G2 oballGroupP13N25G3 oballGroupP13N25G4 oballOutputP13N25,
    nodeChecks_of_five (s := nodeShift 13) rfl oballGroupP13N26G0 oballGroupP13N26G1
      oballGroupP13N26G2 oballGroupP13N26G3 oballGroupP13N26G4 oballOutputP13N26,
    nodeChecks_of_five (s := nodeShift 13) rfl oballGroupP13N27G0 oballGroupP13N27G1
      oballGroupP13N27G2 oballGroupP13N27G3 oballGroupP13N27G4 oballOutputP13N27,
    nodeChecks_of_five (s := nodeShift 13) rfl oballGroupP13N28G0 oballGroupP13N28G1
      oballGroupP13N28G2 oballGroupP13N28G3 oballGroupP13N28G4 oballOutputP13N28,
    nodeChecks_of_five (s := nodeShift 13) rfl oballGroupP13N29G0 oballGroupP13N29G1
      oballGroupP13N29G2 oballGroupP13N29G3 oballGroupP13N29G4 oballOutputP13N29,
    nodeChecks_of_five (s := nodeShift 13) rfl oballGroupP13N30G0 oballGroupP13N30G1
      oballGroupP13N30G2 oballGroupP13N30G3 oballGroupP13N30G4 oballOutputP13N30,
    nodeChecks_of_five (s := nodeShift 13) rfl oballGroupP13N31G0 oballGroupP13N31G1
      oballGroupP13N31G2 oballGroupP13N31G3 oballGroupP13N31G4 oballOutputP13N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `13`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP13G0 : ℕ := kernel_nat% (panelSumNat 13 0 oballPanelOutP13)

/-- The literal of the block `0` of panel `13` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP13G0 :
    (oballPanelSumP13G0 : ℤ) = panelSumInt 13 0 oballPanelOutP13 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `13`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP13G1 : ℕ := kernel_nat% (panelSumNat 13 1 oballPanelOutP13)

/-- The literal of the block `1` of panel `13` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP13G1 :
    (oballPanelSumP13G1 : ℤ) = panelSumInt 13 1 oballPanelOutP13 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `13`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP13G2 : ℕ := kernel_nat% (panelSumNat 13 2 oballPanelOutP13)

/-- The literal of the block `2` of panel `13` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP13G2 :
    (oballPanelSumP13G2 : ℤ) = panelSumInt 13 2 oballPanelOutP13 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `13`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP13G3 : ℕ := kernel_nat% (panelSumNat 13 3 oballPanelOutP13)

/-- The literal of the block `3` of panel `13` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP13G3 :
    (oballPanelSumP13G3 : ℤ) = panelSumInt 13 3 oballPanelOutP13 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `13`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP13G4 : ℕ := kernel_nat% (panelSumNat 13 4 oballPanelOutP13)

/-- The literal of the block `4` of panel `13` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP13G4 :
    (oballPanelSumP13G4 : ℤ) = panelSumInt 13 4 oballPanelOutP13 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `13`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP13 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP13G0, oballPanelSumP13G1, oballPanelSumP13G2, oballPanelSumP13G3,
    oballPanelSumP13G4] g 0

/-- **The sums of the rule on panel `13`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 13` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP13 : ∀ g < 5, (oballPanelSumsP13 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 13 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 13 g fun i hi ↦ (oballPanelChecksP13 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP13G0, oballPanelSumEqP13G1, oballPanelSumEqP13G2,
    oballPanelSumEqP13G3, oballPanelSumEqP13G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
