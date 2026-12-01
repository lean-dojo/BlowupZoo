/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P52Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P52Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P52Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P52Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P52Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P52Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P52Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P52Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `52`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `52` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP52` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP52` (one example): `NodeChecks 52 i (oballPanelOutP52 i)` for `i < 32`.
* `oballPanelSumP52G<g>`, `oballPanelSumEqP52G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP52`, `oballPanelPairSumP52` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 52` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 52` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP52N<i>G<g>`,
`oballOutputP52N<i>` of the node modules `P52Q0.lean` to `P52Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `52`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP52 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP52N0, oballOutP52N1, oballOutP52N2, oballOutP52N3, oballOutP52N4,
    oballOutP52N5, oballOutP52N6, oballOutP52N7, oballOutP52N8, oballOutP52N9,
    oballOutP52N10, oballOutP52N11, oballOutP52N12, oballOutP52N13, oballOutP52N14,
    oballOutP52N15, oballOutP52N16, oballOutP52N17, oballOutP52N18, oballOutP52N19,
    oballOutP52N20, oballOutP52N21, oballOutP52N22, oballOutP52N23, oballOutP52N24,
    oballOutP52N25, oballOutP52N26, oballOutP52N27, oballOutP52N28, oballOutP52N29,
    oballOutP52N30, oballOutP52N31] i 0

/-- **Every node of panel `52` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP52 : ∀ i < 32, NodeChecks 52 i (oballPanelOutP52 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 52) rfl oballGroupP52N0G0 oballGroupP52N0G1 oballGroupP52N0G2
      oballGroupP52N0G3 oballGroupP52N0G4 oballOutputP52N0,
    nodeChecks_of_five (s := nodeShift 52) rfl oballGroupP52N1G0 oballGroupP52N1G1 oballGroupP52N1G2
      oballGroupP52N1G3 oballGroupP52N1G4 oballOutputP52N1,
    nodeChecks_of_five (s := nodeShift 52) rfl oballGroupP52N2G0 oballGroupP52N2G1 oballGroupP52N2G2
      oballGroupP52N2G3 oballGroupP52N2G4 oballOutputP52N2,
    nodeChecks_of_five (s := nodeShift 52) rfl oballGroupP52N3G0 oballGroupP52N3G1 oballGroupP52N3G2
      oballGroupP52N3G3 oballGroupP52N3G4 oballOutputP52N3,
    nodeChecks_of_five (s := nodeShift 52) rfl oballGroupP52N4G0 oballGroupP52N4G1 oballGroupP52N4G2
      oballGroupP52N4G3 oballGroupP52N4G4 oballOutputP52N4,
    nodeChecks_of_five (s := nodeShift 52) rfl oballGroupP52N5G0 oballGroupP52N5G1 oballGroupP52N5G2
      oballGroupP52N5G3 oballGroupP52N5G4 oballOutputP52N5,
    nodeChecks_of_five (s := nodeShift 52) rfl oballGroupP52N6G0 oballGroupP52N6G1 oballGroupP52N6G2
      oballGroupP52N6G3 oballGroupP52N6G4 oballOutputP52N6,
    nodeChecks_of_five (s := nodeShift 52) rfl oballGroupP52N7G0 oballGroupP52N7G1 oballGroupP52N7G2
      oballGroupP52N7G3 oballGroupP52N7G4 oballOutputP52N7,
    nodeChecks_of_five (s := nodeShift 52) rfl oballGroupP52N8G0 oballGroupP52N8G1 oballGroupP52N8G2
      oballGroupP52N8G3 oballGroupP52N8G4 oballOutputP52N8,
    nodeChecks_of_five (s := nodeShift 52) rfl oballGroupP52N9G0 oballGroupP52N9G1 oballGroupP52N9G2
      oballGroupP52N9G3 oballGroupP52N9G4 oballOutputP52N9,
    nodeChecks_of_five (s := nodeShift 52) rfl oballGroupP52N10G0 oballGroupP52N10G1
      oballGroupP52N10G2 oballGroupP52N10G3 oballGroupP52N10G4 oballOutputP52N10,
    nodeChecks_of_five (s := nodeShift 52) rfl oballGroupP52N11G0 oballGroupP52N11G1
      oballGroupP52N11G2 oballGroupP52N11G3 oballGroupP52N11G4 oballOutputP52N11,
    nodeChecks_of_five (s := nodeShift 52) rfl oballGroupP52N12G0 oballGroupP52N12G1
      oballGroupP52N12G2 oballGroupP52N12G3 oballGroupP52N12G4 oballOutputP52N12,
    nodeChecks_of_five (s := nodeShift 52) rfl oballGroupP52N13G0 oballGroupP52N13G1
      oballGroupP52N13G2 oballGroupP52N13G3 oballGroupP52N13G4 oballOutputP52N13,
    nodeChecks_of_five (s := nodeShift 52) rfl oballGroupP52N14G0 oballGroupP52N14G1
      oballGroupP52N14G2 oballGroupP52N14G3 oballGroupP52N14G4 oballOutputP52N14,
    nodeChecks_of_five (s := nodeShift 52) rfl oballGroupP52N15G0 oballGroupP52N15G1
      oballGroupP52N15G2 oballGroupP52N15G3 oballGroupP52N15G4 oballOutputP52N15,
    nodeChecks_of_five (s := nodeShift 52) rfl oballGroupP52N16G0 oballGroupP52N16G1
      oballGroupP52N16G2 oballGroupP52N16G3 oballGroupP52N16G4 oballOutputP52N16,
    nodeChecks_of_five (s := nodeShift 52) rfl oballGroupP52N17G0 oballGroupP52N17G1
      oballGroupP52N17G2 oballGroupP52N17G3 oballGroupP52N17G4 oballOutputP52N17,
    nodeChecks_of_five (s := nodeShift 52) rfl oballGroupP52N18G0 oballGroupP52N18G1
      oballGroupP52N18G2 oballGroupP52N18G3 oballGroupP52N18G4 oballOutputP52N18,
    nodeChecks_of_five (s := nodeShift 52) rfl oballGroupP52N19G0 oballGroupP52N19G1
      oballGroupP52N19G2 oballGroupP52N19G3 oballGroupP52N19G4 oballOutputP52N19,
    nodeChecks_of_five (s := nodeShift 52) rfl oballGroupP52N20G0 oballGroupP52N20G1
      oballGroupP52N20G2 oballGroupP52N20G3 oballGroupP52N20G4 oballOutputP52N20,
    nodeChecks_of_five (s := nodeShift 52) rfl oballGroupP52N21G0 oballGroupP52N21G1
      oballGroupP52N21G2 oballGroupP52N21G3 oballGroupP52N21G4 oballOutputP52N21,
    nodeChecks_of_five (s := nodeShift 52) rfl oballGroupP52N22G0 oballGroupP52N22G1
      oballGroupP52N22G2 oballGroupP52N22G3 oballGroupP52N22G4 oballOutputP52N22,
    nodeChecks_of_five (s := nodeShift 52) rfl oballGroupP52N23G0 oballGroupP52N23G1
      oballGroupP52N23G2 oballGroupP52N23G3 oballGroupP52N23G4 oballOutputP52N23,
    nodeChecks_of_five (s := nodeShift 52) rfl oballGroupP52N24G0 oballGroupP52N24G1
      oballGroupP52N24G2 oballGroupP52N24G3 oballGroupP52N24G4 oballOutputP52N24,
    nodeChecks_of_five (s := nodeShift 52) rfl oballGroupP52N25G0 oballGroupP52N25G1
      oballGroupP52N25G2 oballGroupP52N25G3 oballGroupP52N25G4 oballOutputP52N25,
    nodeChecks_of_five (s := nodeShift 52) rfl oballGroupP52N26G0 oballGroupP52N26G1
      oballGroupP52N26G2 oballGroupP52N26G3 oballGroupP52N26G4 oballOutputP52N26,
    nodeChecks_of_five (s := nodeShift 52) rfl oballGroupP52N27G0 oballGroupP52N27G1
      oballGroupP52N27G2 oballGroupP52N27G3 oballGroupP52N27G4 oballOutputP52N27,
    nodeChecks_of_five (s := nodeShift 52) rfl oballGroupP52N28G0 oballGroupP52N28G1
      oballGroupP52N28G2 oballGroupP52N28G3 oballGroupP52N28G4 oballOutputP52N28,
    nodeChecks_of_five (s := nodeShift 52) rfl oballGroupP52N29G0 oballGroupP52N29G1
      oballGroupP52N29G2 oballGroupP52N29G3 oballGroupP52N29G4 oballOutputP52N29,
    nodeChecks_of_five (s := nodeShift 52) rfl oballGroupP52N30G0 oballGroupP52N30G1
      oballGroupP52N30G2 oballGroupP52N30G3 oballGroupP52N30G4 oballOutputP52N30,
    nodeChecks_of_five (s := nodeShift 52) rfl oballGroupP52N31G0 oballGroupP52N31G1
      oballGroupP52N31G2 oballGroupP52N31G3 oballGroupP52N31G4 oballOutputP52N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `52`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP52G0 : ℕ := kernel_nat% (panelSumNat 52 0 oballPanelOutP52)

/-- The literal of the block `0` of panel `52` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP52G0 :
    (oballPanelSumP52G0 : ℤ) = panelSumInt 52 0 oballPanelOutP52 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `52`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP52G1 : ℕ := kernel_nat% (panelSumNat 52 1 oballPanelOutP52)

/-- The literal of the block `1` of panel `52` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP52G1 :
    (oballPanelSumP52G1 : ℤ) = panelSumInt 52 1 oballPanelOutP52 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `52`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP52G2 : ℕ := kernel_nat% (panelSumNat 52 2 oballPanelOutP52)

/-- The literal of the block `2` of panel `52` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP52G2 :
    (oballPanelSumP52G2 : ℤ) = panelSumInt 52 2 oballPanelOutP52 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `52`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP52G3 : ℕ := kernel_nat% (panelSumNat 52 3 oballPanelOutP52)

/-- The literal of the block `3` of panel `52` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP52G3 :
    (oballPanelSumP52G3 : ℤ) = panelSumInt 52 3 oballPanelOutP52 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `52`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP52G4 : ℕ := kernel_nat% (panelSumNat 52 4 oballPanelOutP52)

/-- The literal of the block `4` of panel `52` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP52G4 :
    (oballPanelSumP52G4 : ℤ) = panelSumInt 52 4 oballPanelOutP52 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `52`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP52 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP52G0, oballPanelSumP52G1, oballPanelSumP52G2, oballPanelSumP52G3,
    oballPanelSumP52G4] g 0

/-- **The sums of the rule on panel `52`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 52` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP52 : ∀ g < 5, (oballPanelSumsP52 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 52 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 52 g fun i hi ↦ (oballPanelChecksP52 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP52G0, oballPanelSumEqP52G1, oballPanelSumEqP52G2,
    oballPanelSumEqP52G3, oballPanelSumEqP52G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
