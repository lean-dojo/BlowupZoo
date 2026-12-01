/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P24Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P24Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P24Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P24Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P24Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P24Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P24Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P24Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `24`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `24` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP24` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP24` (one example): `NodeChecks 24 i (oballPanelOutP24 i)` for `i < 32`.
* `oballPanelSumP24G<g>`, `oballPanelSumEqP24G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP24`, `oballPanelPairSumP24` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 24` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 24` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP24N<i>G<g>`,
`oballOutputP24N<i>` of the node modules `P24Q0.lean` to `P24Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `24`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP24 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP24N0, oballOutP24N1, oballOutP24N2, oballOutP24N3, oballOutP24N4,
    oballOutP24N5, oballOutP24N6, oballOutP24N7, oballOutP24N8, oballOutP24N9,
    oballOutP24N10, oballOutP24N11, oballOutP24N12, oballOutP24N13, oballOutP24N14,
    oballOutP24N15, oballOutP24N16, oballOutP24N17, oballOutP24N18, oballOutP24N19,
    oballOutP24N20, oballOutP24N21, oballOutP24N22, oballOutP24N23, oballOutP24N24,
    oballOutP24N25, oballOutP24N26, oballOutP24N27, oballOutP24N28, oballOutP24N29,
    oballOutP24N30, oballOutP24N31] i 0

/-- **Every node of panel `24` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP24 : ∀ i < 32, NodeChecks 24 i (oballPanelOutP24 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 24) rfl oballGroupP24N0G0 oballGroupP24N0G1 oballGroupP24N0G2
      oballGroupP24N0G3 oballGroupP24N0G4 oballOutputP24N0,
    nodeChecks_of_five (s := nodeShift 24) rfl oballGroupP24N1G0 oballGroupP24N1G1 oballGroupP24N1G2
      oballGroupP24N1G3 oballGroupP24N1G4 oballOutputP24N1,
    nodeChecks_of_five (s := nodeShift 24) rfl oballGroupP24N2G0 oballGroupP24N2G1 oballGroupP24N2G2
      oballGroupP24N2G3 oballGroupP24N2G4 oballOutputP24N2,
    nodeChecks_of_five (s := nodeShift 24) rfl oballGroupP24N3G0 oballGroupP24N3G1 oballGroupP24N3G2
      oballGroupP24N3G3 oballGroupP24N3G4 oballOutputP24N3,
    nodeChecks_of_five (s := nodeShift 24) rfl oballGroupP24N4G0 oballGroupP24N4G1 oballGroupP24N4G2
      oballGroupP24N4G3 oballGroupP24N4G4 oballOutputP24N4,
    nodeChecks_of_five (s := nodeShift 24) rfl oballGroupP24N5G0 oballGroupP24N5G1 oballGroupP24N5G2
      oballGroupP24N5G3 oballGroupP24N5G4 oballOutputP24N5,
    nodeChecks_of_five (s := nodeShift 24) rfl oballGroupP24N6G0 oballGroupP24N6G1 oballGroupP24N6G2
      oballGroupP24N6G3 oballGroupP24N6G4 oballOutputP24N6,
    nodeChecks_of_five (s := nodeShift 24) rfl oballGroupP24N7G0 oballGroupP24N7G1 oballGroupP24N7G2
      oballGroupP24N7G3 oballGroupP24N7G4 oballOutputP24N7,
    nodeChecks_of_five (s := nodeShift 24) rfl oballGroupP24N8G0 oballGroupP24N8G1 oballGroupP24N8G2
      oballGroupP24N8G3 oballGroupP24N8G4 oballOutputP24N8,
    nodeChecks_of_five (s := nodeShift 24) rfl oballGroupP24N9G0 oballGroupP24N9G1 oballGroupP24N9G2
      oballGroupP24N9G3 oballGroupP24N9G4 oballOutputP24N9,
    nodeChecks_of_five (s := nodeShift 24) rfl oballGroupP24N10G0 oballGroupP24N10G1
      oballGroupP24N10G2 oballGroupP24N10G3 oballGroupP24N10G4 oballOutputP24N10,
    nodeChecks_of_five (s := nodeShift 24) rfl oballGroupP24N11G0 oballGroupP24N11G1
      oballGroupP24N11G2 oballGroupP24N11G3 oballGroupP24N11G4 oballOutputP24N11,
    nodeChecks_of_five (s := nodeShift 24) rfl oballGroupP24N12G0 oballGroupP24N12G1
      oballGroupP24N12G2 oballGroupP24N12G3 oballGroupP24N12G4 oballOutputP24N12,
    nodeChecks_of_five (s := nodeShift 24) rfl oballGroupP24N13G0 oballGroupP24N13G1
      oballGroupP24N13G2 oballGroupP24N13G3 oballGroupP24N13G4 oballOutputP24N13,
    nodeChecks_of_five (s := nodeShift 24) rfl oballGroupP24N14G0 oballGroupP24N14G1
      oballGroupP24N14G2 oballGroupP24N14G3 oballGroupP24N14G4 oballOutputP24N14,
    nodeChecks_of_five (s := nodeShift 24) rfl oballGroupP24N15G0 oballGroupP24N15G1
      oballGroupP24N15G2 oballGroupP24N15G3 oballGroupP24N15G4 oballOutputP24N15,
    nodeChecks_of_five (s := nodeShift 24) rfl oballGroupP24N16G0 oballGroupP24N16G1
      oballGroupP24N16G2 oballGroupP24N16G3 oballGroupP24N16G4 oballOutputP24N16,
    nodeChecks_of_five (s := nodeShift 24) rfl oballGroupP24N17G0 oballGroupP24N17G1
      oballGroupP24N17G2 oballGroupP24N17G3 oballGroupP24N17G4 oballOutputP24N17,
    nodeChecks_of_five (s := nodeShift 24) rfl oballGroupP24N18G0 oballGroupP24N18G1
      oballGroupP24N18G2 oballGroupP24N18G3 oballGroupP24N18G4 oballOutputP24N18,
    nodeChecks_of_five (s := nodeShift 24) rfl oballGroupP24N19G0 oballGroupP24N19G1
      oballGroupP24N19G2 oballGroupP24N19G3 oballGroupP24N19G4 oballOutputP24N19,
    nodeChecks_of_five (s := nodeShift 24) rfl oballGroupP24N20G0 oballGroupP24N20G1
      oballGroupP24N20G2 oballGroupP24N20G3 oballGroupP24N20G4 oballOutputP24N20,
    nodeChecks_of_five (s := nodeShift 24) rfl oballGroupP24N21G0 oballGroupP24N21G1
      oballGroupP24N21G2 oballGroupP24N21G3 oballGroupP24N21G4 oballOutputP24N21,
    nodeChecks_of_five (s := nodeShift 24) rfl oballGroupP24N22G0 oballGroupP24N22G1
      oballGroupP24N22G2 oballGroupP24N22G3 oballGroupP24N22G4 oballOutputP24N22,
    nodeChecks_of_five (s := nodeShift 24) rfl oballGroupP24N23G0 oballGroupP24N23G1
      oballGroupP24N23G2 oballGroupP24N23G3 oballGroupP24N23G4 oballOutputP24N23,
    nodeChecks_of_five (s := nodeShift 24) rfl oballGroupP24N24G0 oballGroupP24N24G1
      oballGroupP24N24G2 oballGroupP24N24G3 oballGroupP24N24G4 oballOutputP24N24,
    nodeChecks_of_five (s := nodeShift 24) rfl oballGroupP24N25G0 oballGroupP24N25G1
      oballGroupP24N25G2 oballGroupP24N25G3 oballGroupP24N25G4 oballOutputP24N25,
    nodeChecks_of_five (s := nodeShift 24) rfl oballGroupP24N26G0 oballGroupP24N26G1
      oballGroupP24N26G2 oballGroupP24N26G3 oballGroupP24N26G4 oballOutputP24N26,
    nodeChecks_of_five (s := nodeShift 24) rfl oballGroupP24N27G0 oballGroupP24N27G1
      oballGroupP24N27G2 oballGroupP24N27G3 oballGroupP24N27G4 oballOutputP24N27,
    nodeChecks_of_five (s := nodeShift 24) rfl oballGroupP24N28G0 oballGroupP24N28G1
      oballGroupP24N28G2 oballGroupP24N28G3 oballGroupP24N28G4 oballOutputP24N28,
    nodeChecks_of_five (s := nodeShift 24) rfl oballGroupP24N29G0 oballGroupP24N29G1
      oballGroupP24N29G2 oballGroupP24N29G3 oballGroupP24N29G4 oballOutputP24N29,
    nodeChecks_of_five (s := nodeShift 24) rfl oballGroupP24N30G0 oballGroupP24N30G1
      oballGroupP24N30G2 oballGroupP24N30G3 oballGroupP24N30G4 oballOutputP24N30,
    nodeChecks_of_five (s := nodeShift 24) rfl oballGroupP24N31G0 oballGroupP24N31G1
      oballGroupP24N31G2 oballGroupP24N31G3 oballGroupP24N31G4 oballOutputP24N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `24`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP24G0 : ℕ := kernel_nat% (panelSumNat 24 0 oballPanelOutP24)

/-- The literal of the block `0` of panel `24` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP24G0 :
    (oballPanelSumP24G0 : ℤ) = panelSumInt 24 0 oballPanelOutP24 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `24`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP24G1 : ℕ := kernel_nat% (panelSumNat 24 1 oballPanelOutP24)

/-- The literal of the block `1` of panel `24` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP24G1 :
    (oballPanelSumP24G1 : ℤ) = panelSumInt 24 1 oballPanelOutP24 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `24`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP24G2 : ℕ := kernel_nat% (panelSumNat 24 2 oballPanelOutP24)

/-- The literal of the block `2` of panel `24` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP24G2 :
    (oballPanelSumP24G2 : ℤ) = panelSumInt 24 2 oballPanelOutP24 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `24`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP24G3 : ℕ := kernel_nat% (panelSumNat 24 3 oballPanelOutP24)

/-- The literal of the block `3` of panel `24` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP24G3 :
    (oballPanelSumP24G3 : ℤ) = panelSumInt 24 3 oballPanelOutP24 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `24`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP24G4 : ℕ := kernel_nat% (panelSumNat 24 4 oballPanelOutP24)

/-- The literal of the block `4` of panel `24` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP24G4 :
    (oballPanelSumP24G4 : ℤ) = panelSumInt 24 4 oballPanelOutP24 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `24`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP24 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP24G0, oballPanelSumP24G1, oballPanelSumP24G2, oballPanelSumP24G3,
    oballPanelSumP24G4] g 0

/-- **The sums of the rule on panel `24`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 24` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP24 : ∀ g < 5, (oballPanelSumsP24 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 24 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 24 g fun i hi ↦ (oballPanelChecksP24 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP24G0, oballPanelSumEqP24G1, oballPanelSumEqP24G2,
    oballPanelSumEqP24G3, oballPanelSumEqP24G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
