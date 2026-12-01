/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P53Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P53Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P53Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P53Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P53Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P53Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P53Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P53Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `53`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `53` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP53` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP53` (one example): `NodeChecks 53 i (oballPanelOutP53 i)` for `i < 32`.
* `oballPanelSumP53G<g>`, `oballPanelSumEqP53G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP53`, `oballPanelPairSumP53` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 53` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 53` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP53N<i>G<g>`,
`oballOutputP53N<i>` of the node modules `P53Q0.lean` to `P53Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `53`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP53 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP53N0, oballOutP53N1, oballOutP53N2, oballOutP53N3, oballOutP53N4,
    oballOutP53N5, oballOutP53N6, oballOutP53N7, oballOutP53N8, oballOutP53N9,
    oballOutP53N10, oballOutP53N11, oballOutP53N12, oballOutP53N13, oballOutP53N14,
    oballOutP53N15, oballOutP53N16, oballOutP53N17, oballOutP53N18, oballOutP53N19,
    oballOutP53N20, oballOutP53N21, oballOutP53N22, oballOutP53N23, oballOutP53N24,
    oballOutP53N25, oballOutP53N26, oballOutP53N27, oballOutP53N28, oballOutP53N29,
    oballOutP53N30, oballOutP53N31] i 0

/-- **Every node of panel `53` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP53 : ∀ i < 32, NodeChecks 53 i (oballPanelOutP53 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 53) rfl oballGroupP53N0G0 oballGroupP53N0G1 oballGroupP53N0G2
      oballGroupP53N0G3 oballGroupP53N0G4 oballOutputP53N0,
    nodeChecks_of_five (s := nodeShift 53) rfl oballGroupP53N1G0 oballGroupP53N1G1 oballGroupP53N1G2
      oballGroupP53N1G3 oballGroupP53N1G4 oballOutputP53N1,
    nodeChecks_of_five (s := nodeShift 53) rfl oballGroupP53N2G0 oballGroupP53N2G1 oballGroupP53N2G2
      oballGroupP53N2G3 oballGroupP53N2G4 oballOutputP53N2,
    nodeChecks_of_five (s := nodeShift 53) rfl oballGroupP53N3G0 oballGroupP53N3G1 oballGroupP53N3G2
      oballGroupP53N3G3 oballGroupP53N3G4 oballOutputP53N3,
    nodeChecks_of_five (s := nodeShift 53) rfl oballGroupP53N4G0 oballGroupP53N4G1 oballGroupP53N4G2
      oballGroupP53N4G3 oballGroupP53N4G4 oballOutputP53N4,
    nodeChecks_of_five (s := nodeShift 53) rfl oballGroupP53N5G0 oballGroupP53N5G1 oballGroupP53N5G2
      oballGroupP53N5G3 oballGroupP53N5G4 oballOutputP53N5,
    nodeChecks_of_five (s := nodeShift 53) rfl oballGroupP53N6G0 oballGroupP53N6G1 oballGroupP53N6G2
      oballGroupP53N6G3 oballGroupP53N6G4 oballOutputP53N6,
    nodeChecks_of_five (s := nodeShift 53) rfl oballGroupP53N7G0 oballGroupP53N7G1 oballGroupP53N7G2
      oballGroupP53N7G3 oballGroupP53N7G4 oballOutputP53N7,
    nodeChecks_of_five (s := nodeShift 53) rfl oballGroupP53N8G0 oballGroupP53N8G1 oballGroupP53N8G2
      oballGroupP53N8G3 oballGroupP53N8G4 oballOutputP53N8,
    nodeChecks_of_five (s := nodeShift 53) rfl oballGroupP53N9G0 oballGroupP53N9G1 oballGroupP53N9G2
      oballGroupP53N9G3 oballGroupP53N9G4 oballOutputP53N9,
    nodeChecks_of_five (s := nodeShift 53) rfl oballGroupP53N10G0 oballGroupP53N10G1
      oballGroupP53N10G2 oballGroupP53N10G3 oballGroupP53N10G4 oballOutputP53N10,
    nodeChecks_of_five (s := nodeShift 53) rfl oballGroupP53N11G0 oballGroupP53N11G1
      oballGroupP53N11G2 oballGroupP53N11G3 oballGroupP53N11G4 oballOutputP53N11,
    nodeChecks_of_five (s := nodeShift 53) rfl oballGroupP53N12G0 oballGroupP53N12G1
      oballGroupP53N12G2 oballGroupP53N12G3 oballGroupP53N12G4 oballOutputP53N12,
    nodeChecks_of_five (s := nodeShift 53) rfl oballGroupP53N13G0 oballGroupP53N13G1
      oballGroupP53N13G2 oballGroupP53N13G3 oballGroupP53N13G4 oballOutputP53N13,
    nodeChecks_of_five (s := nodeShift 53) rfl oballGroupP53N14G0 oballGroupP53N14G1
      oballGroupP53N14G2 oballGroupP53N14G3 oballGroupP53N14G4 oballOutputP53N14,
    nodeChecks_of_five (s := nodeShift 53) rfl oballGroupP53N15G0 oballGroupP53N15G1
      oballGroupP53N15G2 oballGroupP53N15G3 oballGroupP53N15G4 oballOutputP53N15,
    nodeChecks_of_five (s := nodeShift 53) rfl oballGroupP53N16G0 oballGroupP53N16G1
      oballGroupP53N16G2 oballGroupP53N16G3 oballGroupP53N16G4 oballOutputP53N16,
    nodeChecks_of_five (s := nodeShift 53) rfl oballGroupP53N17G0 oballGroupP53N17G1
      oballGroupP53N17G2 oballGroupP53N17G3 oballGroupP53N17G4 oballOutputP53N17,
    nodeChecks_of_five (s := nodeShift 53) rfl oballGroupP53N18G0 oballGroupP53N18G1
      oballGroupP53N18G2 oballGroupP53N18G3 oballGroupP53N18G4 oballOutputP53N18,
    nodeChecks_of_five (s := nodeShift 53) rfl oballGroupP53N19G0 oballGroupP53N19G1
      oballGroupP53N19G2 oballGroupP53N19G3 oballGroupP53N19G4 oballOutputP53N19,
    nodeChecks_of_five (s := nodeShift 53) rfl oballGroupP53N20G0 oballGroupP53N20G1
      oballGroupP53N20G2 oballGroupP53N20G3 oballGroupP53N20G4 oballOutputP53N20,
    nodeChecks_of_five (s := nodeShift 53) rfl oballGroupP53N21G0 oballGroupP53N21G1
      oballGroupP53N21G2 oballGroupP53N21G3 oballGroupP53N21G4 oballOutputP53N21,
    nodeChecks_of_five (s := nodeShift 53) rfl oballGroupP53N22G0 oballGroupP53N22G1
      oballGroupP53N22G2 oballGroupP53N22G3 oballGroupP53N22G4 oballOutputP53N22,
    nodeChecks_of_five (s := nodeShift 53) rfl oballGroupP53N23G0 oballGroupP53N23G1
      oballGroupP53N23G2 oballGroupP53N23G3 oballGroupP53N23G4 oballOutputP53N23,
    nodeChecks_of_five (s := nodeShift 53) rfl oballGroupP53N24G0 oballGroupP53N24G1
      oballGroupP53N24G2 oballGroupP53N24G3 oballGroupP53N24G4 oballOutputP53N24,
    nodeChecks_of_five (s := nodeShift 53) rfl oballGroupP53N25G0 oballGroupP53N25G1
      oballGroupP53N25G2 oballGroupP53N25G3 oballGroupP53N25G4 oballOutputP53N25,
    nodeChecks_of_five (s := nodeShift 53) rfl oballGroupP53N26G0 oballGroupP53N26G1
      oballGroupP53N26G2 oballGroupP53N26G3 oballGroupP53N26G4 oballOutputP53N26,
    nodeChecks_of_five (s := nodeShift 53) rfl oballGroupP53N27G0 oballGroupP53N27G1
      oballGroupP53N27G2 oballGroupP53N27G3 oballGroupP53N27G4 oballOutputP53N27,
    nodeChecks_of_five (s := nodeShift 53) rfl oballGroupP53N28G0 oballGroupP53N28G1
      oballGroupP53N28G2 oballGroupP53N28G3 oballGroupP53N28G4 oballOutputP53N28,
    nodeChecks_of_five (s := nodeShift 53) rfl oballGroupP53N29G0 oballGroupP53N29G1
      oballGroupP53N29G2 oballGroupP53N29G3 oballGroupP53N29G4 oballOutputP53N29,
    nodeChecks_of_five (s := nodeShift 53) rfl oballGroupP53N30G0 oballGroupP53N30G1
      oballGroupP53N30G2 oballGroupP53N30G3 oballGroupP53N30G4 oballOutputP53N30,
    nodeChecks_of_five (s := nodeShift 53) rfl oballGroupP53N31G0 oballGroupP53N31G1
      oballGroupP53N31G2 oballGroupP53N31G3 oballGroupP53N31G4 oballOutputP53N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `53`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP53G0 : ℕ := kernel_nat% (panelSumNat 53 0 oballPanelOutP53)

/-- The literal of the block `0` of panel `53` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP53G0 :
    (oballPanelSumP53G0 : ℤ) = panelSumInt 53 0 oballPanelOutP53 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `53`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP53G1 : ℕ := kernel_nat% (panelSumNat 53 1 oballPanelOutP53)

/-- The literal of the block `1` of panel `53` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP53G1 :
    (oballPanelSumP53G1 : ℤ) = panelSumInt 53 1 oballPanelOutP53 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `53`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP53G2 : ℕ := kernel_nat% (panelSumNat 53 2 oballPanelOutP53)

/-- The literal of the block `2` of panel `53` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP53G2 :
    (oballPanelSumP53G2 : ℤ) = panelSumInt 53 2 oballPanelOutP53 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `53`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP53G3 : ℕ := kernel_nat% (panelSumNat 53 3 oballPanelOutP53)

/-- The literal of the block `3` of panel `53` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP53G3 :
    (oballPanelSumP53G3 : ℤ) = panelSumInt 53 3 oballPanelOutP53 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `53`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP53G4 : ℕ := kernel_nat% (panelSumNat 53 4 oballPanelOutP53)

/-- The literal of the block `4` of panel `53` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP53G4 :
    (oballPanelSumP53G4 : ℤ) = panelSumInt 53 4 oballPanelOutP53 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `53`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP53 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP53G0, oballPanelSumP53G1, oballPanelSumP53G2, oballPanelSumP53G3,
    oballPanelSumP53G4] g 0

/-- **The sums of the rule on panel `53`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 53` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP53 : ∀ g < 5, (oballPanelSumsP53 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 53 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 53 g fun i hi ↦ (oballPanelChecksP53 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP53G0, oballPanelSumEqP53G1, oballPanelSumEqP53G2,
    oballPanelSumEqP53G3, oballPanelSumEqP53G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
