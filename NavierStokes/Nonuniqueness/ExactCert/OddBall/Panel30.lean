/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P30Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P30Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P30Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P30Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P30Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P30Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P30Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P30Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `30`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `30` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP30` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP30` (one example): `NodeChecks 30 i (oballPanelOutP30 i)` for `i < 32`.
* `oballPanelSumP30G<g>`, `oballPanelSumEqP30G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP30`, `oballPanelPairSumP30` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 30` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 30` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP30N<i>G<g>`,
`oballOutputP30N<i>` of the node modules `P30Q0.lean` to `P30Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `30`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP30 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP30N0, oballOutP30N1, oballOutP30N2, oballOutP30N3, oballOutP30N4,
    oballOutP30N5, oballOutP30N6, oballOutP30N7, oballOutP30N8, oballOutP30N9,
    oballOutP30N10, oballOutP30N11, oballOutP30N12, oballOutP30N13, oballOutP30N14,
    oballOutP30N15, oballOutP30N16, oballOutP30N17, oballOutP30N18, oballOutP30N19,
    oballOutP30N20, oballOutP30N21, oballOutP30N22, oballOutP30N23, oballOutP30N24,
    oballOutP30N25, oballOutP30N26, oballOutP30N27, oballOutP30N28, oballOutP30N29,
    oballOutP30N30, oballOutP30N31] i 0

/-- **Every node of panel `30` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP30 : ∀ i < 32, NodeChecks 30 i (oballPanelOutP30 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 30) rfl oballGroupP30N0G0 oballGroupP30N0G1 oballGroupP30N0G2
      oballGroupP30N0G3 oballGroupP30N0G4 oballOutputP30N0,
    nodeChecks_of_five (s := nodeShift 30) rfl oballGroupP30N1G0 oballGroupP30N1G1 oballGroupP30N1G2
      oballGroupP30N1G3 oballGroupP30N1G4 oballOutputP30N1,
    nodeChecks_of_five (s := nodeShift 30) rfl oballGroupP30N2G0 oballGroupP30N2G1 oballGroupP30N2G2
      oballGroupP30N2G3 oballGroupP30N2G4 oballOutputP30N2,
    nodeChecks_of_five (s := nodeShift 30) rfl oballGroupP30N3G0 oballGroupP30N3G1 oballGroupP30N3G2
      oballGroupP30N3G3 oballGroupP30N3G4 oballOutputP30N3,
    nodeChecks_of_five (s := nodeShift 30) rfl oballGroupP30N4G0 oballGroupP30N4G1 oballGroupP30N4G2
      oballGroupP30N4G3 oballGroupP30N4G4 oballOutputP30N4,
    nodeChecks_of_five (s := nodeShift 30) rfl oballGroupP30N5G0 oballGroupP30N5G1 oballGroupP30N5G2
      oballGroupP30N5G3 oballGroupP30N5G4 oballOutputP30N5,
    nodeChecks_of_five (s := nodeShift 30) rfl oballGroupP30N6G0 oballGroupP30N6G1 oballGroupP30N6G2
      oballGroupP30N6G3 oballGroupP30N6G4 oballOutputP30N6,
    nodeChecks_of_five (s := nodeShift 30) rfl oballGroupP30N7G0 oballGroupP30N7G1 oballGroupP30N7G2
      oballGroupP30N7G3 oballGroupP30N7G4 oballOutputP30N7,
    nodeChecks_of_five (s := nodeShift 30) rfl oballGroupP30N8G0 oballGroupP30N8G1 oballGroupP30N8G2
      oballGroupP30N8G3 oballGroupP30N8G4 oballOutputP30N8,
    nodeChecks_of_five (s := nodeShift 30) rfl oballGroupP30N9G0 oballGroupP30N9G1 oballGroupP30N9G2
      oballGroupP30N9G3 oballGroupP30N9G4 oballOutputP30N9,
    nodeChecks_of_five (s := nodeShift 30) rfl oballGroupP30N10G0 oballGroupP30N10G1
      oballGroupP30N10G2 oballGroupP30N10G3 oballGroupP30N10G4 oballOutputP30N10,
    nodeChecks_of_five (s := nodeShift 30) rfl oballGroupP30N11G0 oballGroupP30N11G1
      oballGroupP30N11G2 oballGroupP30N11G3 oballGroupP30N11G4 oballOutputP30N11,
    nodeChecks_of_five (s := nodeShift 30) rfl oballGroupP30N12G0 oballGroupP30N12G1
      oballGroupP30N12G2 oballGroupP30N12G3 oballGroupP30N12G4 oballOutputP30N12,
    nodeChecks_of_five (s := nodeShift 30) rfl oballGroupP30N13G0 oballGroupP30N13G1
      oballGroupP30N13G2 oballGroupP30N13G3 oballGroupP30N13G4 oballOutputP30N13,
    nodeChecks_of_five (s := nodeShift 30) rfl oballGroupP30N14G0 oballGroupP30N14G1
      oballGroupP30N14G2 oballGroupP30N14G3 oballGroupP30N14G4 oballOutputP30N14,
    nodeChecks_of_five (s := nodeShift 30) rfl oballGroupP30N15G0 oballGroupP30N15G1
      oballGroupP30N15G2 oballGroupP30N15G3 oballGroupP30N15G4 oballOutputP30N15,
    nodeChecks_of_five (s := nodeShift 30) rfl oballGroupP30N16G0 oballGroupP30N16G1
      oballGroupP30N16G2 oballGroupP30N16G3 oballGroupP30N16G4 oballOutputP30N16,
    nodeChecks_of_five (s := nodeShift 30) rfl oballGroupP30N17G0 oballGroupP30N17G1
      oballGroupP30N17G2 oballGroupP30N17G3 oballGroupP30N17G4 oballOutputP30N17,
    nodeChecks_of_five (s := nodeShift 30) rfl oballGroupP30N18G0 oballGroupP30N18G1
      oballGroupP30N18G2 oballGroupP30N18G3 oballGroupP30N18G4 oballOutputP30N18,
    nodeChecks_of_five (s := nodeShift 30) rfl oballGroupP30N19G0 oballGroupP30N19G1
      oballGroupP30N19G2 oballGroupP30N19G3 oballGroupP30N19G4 oballOutputP30N19,
    nodeChecks_of_five (s := nodeShift 30) rfl oballGroupP30N20G0 oballGroupP30N20G1
      oballGroupP30N20G2 oballGroupP30N20G3 oballGroupP30N20G4 oballOutputP30N20,
    nodeChecks_of_five (s := nodeShift 30) rfl oballGroupP30N21G0 oballGroupP30N21G1
      oballGroupP30N21G2 oballGroupP30N21G3 oballGroupP30N21G4 oballOutputP30N21,
    nodeChecks_of_five (s := nodeShift 30) rfl oballGroupP30N22G0 oballGroupP30N22G1
      oballGroupP30N22G2 oballGroupP30N22G3 oballGroupP30N22G4 oballOutputP30N22,
    nodeChecks_of_five (s := nodeShift 30) rfl oballGroupP30N23G0 oballGroupP30N23G1
      oballGroupP30N23G2 oballGroupP30N23G3 oballGroupP30N23G4 oballOutputP30N23,
    nodeChecks_of_five (s := nodeShift 30) rfl oballGroupP30N24G0 oballGroupP30N24G1
      oballGroupP30N24G2 oballGroupP30N24G3 oballGroupP30N24G4 oballOutputP30N24,
    nodeChecks_of_five (s := nodeShift 30) rfl oballGroupP30N25G0 oballGroupP30N25G1
      oballGroupP30N25G2 oballGroupP30N25G3 oballGroupP30N25G4 oballOutputP30N25,
    nodeChecks_of_five (s := nodeShift 30) rfl oballGroupP30N26G0 oballGroupP30N26G1
      oballGroupP30N26G2 oballGroupP30N26G3 oballGroupP30N26G4 oballOutputP30N26,
    nodeChecks_of_five (s := nodeShift 30) rfl oballGroupP30N27G0 oballGroupP30N27G1
      oballGroupP30N27G2 oballGroupP30N27G3 oballGroupP30N27G4 oballOutputP30N27,
    nodeChecks_of_five (s := nodeShift 30) rfl oballGroupP30N28G0 oballGroupP30N28G1
      oballGroupP30N28G2 oballGroupP30N28G3 oballGroupP30N28G4 oballOutputP30N28,
    nodeChecks_of_five (s := nodeShift 30) rfl oballGroupP30N29G0 oballGroupP30N29G1
      oballGroupP30N29G2 oballGroupP30N29G3 oballGroupP30N29G4 oballOutputP30N29,
    nodeChecks_of_five (s := nodeShift 30) rfl oballGroupP30N30G0 oballGroupP30N30G1
      oballGroupP30N30G2 oballGroupP30N30G3 oballGroupP30N30G4 oballOutputP30N30,
    nodeChecks_of_five (s := nodeShift 30) rfl oballGroupP30N31G0 oballGroupP30N31G1
      oballGroupP30N31G2 oballGroupP30N31G3 oballGroupP30N31G4 oballOutputP30N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `30`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP30G0 : ℕ := kernel_nat% (panelSumNat 30 0 oballPanelOutP30)

/-- The literal of the block `0` of panel `30` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP30G0 :
    (oballPanelSumP30G0 : ℤ) = panelSumInt 30 0 oballPanelOutP30 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `30`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP30G1 : ℕ := kernel_nat% (panelSumNat 30 1 oballPanelOutP30)

/-- The literal of the block `1` of panel `30` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP30G1 :
    (oballPanelSumP30G1 : ℤ) = panelSumInt 30 1 oballPanelOutP30 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `30`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP30G2 : ℕ := kernel_nat% (panelSumNat 30 2 oballPanelOutP30)

/-- The literal of the block `2` of panel `30` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP30G2 :
    (oballPanelSumP30G2 : ℤ) = panelSumInt 30 2 oballPanelOutP30 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `30`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP30G3 : ℕ := kernel_nat% (panelSumNat 30 3 oballPanelOutP30)

/-- The literal of the block `3` of panel `30` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP30G3 :
    (oballPanelSumP30G3 : ℤ) = panelSumInt 30 3 oballPanelOutP30 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `30`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP30G4 : ℕ := kernel_nat% (panelSumNat 30 4 oballPanelOutP30)

/-- The literal of the block `4` of panel `30` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP30G4 :
    (oballPanelSumP30G4 : ℤ) = panelSumInt 30 4 oballPanelOutP30 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `30`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP30 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP30G0, oballPanelSumP30G1, oballPanelSumP30G2, oballPanelSumP30G3,
    oballPanelSumP30G4] g 0

/-- **The sums of the rule on panel `30`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 30` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP30 : ∀ g < 5, (oballPanelSumsP30 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 30 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 30 g fun i hi ↦ (oballPanelChecksP30 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP30G0, oballPanelSumEqP30G1, oballPanelSumEqP30G2,
    oballPanelSumEqP30G3, oballPanelSumEqP30G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
