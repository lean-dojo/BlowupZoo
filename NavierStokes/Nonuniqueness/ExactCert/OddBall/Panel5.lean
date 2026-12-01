/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P5Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P5Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P5Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P5Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P5Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P5Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P5Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P5Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `5`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `5` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP5` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP5` (one example): `NodeChecks 5 i (oballPanelOutP5 i)` for `i < 32`.
* `oballPanelSumP5G<g>`, `oballPanelSumEqP5G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP5`, `oballPanelPairSumP5` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 5` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 5` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP5N<i>G<g>`,
`oballOutputP5N<i>` of the node modules `P5Q0.lean` to `P5Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `5`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP5 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP5N0, oballOutP5N1, oballOutP5N2, oballOutP5N3, oballOutP5N4, oballOutP5N5,
    oballOutP5N6, oballOutP5N7, oballOutP5N8, oballOutP5N9, oballOutP5N10, oballOutP5N11,
    oballOutP5N12, oballOutP5N13, oballOutP5N14, oballOutP5N15, oballOutP5N16,
    oballOutP5N17, oballOutP5N18, oballOutP5N19, oballOutP5N20, oballOutP5N21,
    oballOutP5N22, oballOutP5N23, oballOutP5N24, oballOutP5N25, oballOutP5N26,
    oballOutP5N27, oballOutP5N28, oballOutP5N29, oballOutP5N30, oballOutP5N31] i 0

/-- **Every node of panel `5` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP5 : ∀ i < 32, NodeChecks 5 i (oballPanelOutP5 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 5) rfl oballGroupP5N0G0 oballGroupP5N0G1 oballGroupP5N0G2
      oballGroupP5N0G3 oballGroupP5N0G4 oballOutputP5N0,
    nodeChecks_of_five (s := nodeShift 5) rfl oballGroupP5N1G0 oballGroupP5N1G1 oballGroupP5N1G2
      oballGroupP5N1G3 oballGroupP5N1G4 oballOutputP5N1,
    nodeChecks_of_five (s := nodeShift 5) rfl oballGroupP5N2G0 oballGroupP5N2G1 oballGroupP5N2G2
      oballGroupP5N2G3 oballGroupP5N2G4 oballOutputP5N2,
    nodeChecks_of_five (s := nodeShift 5) rfl oballGroupP5N3G0 oballGroupP5N3G1 oballGroupP5N3G2
      oballGroupP5N3G3 oballGroupP5N3G4 oballOutputP5N3,
    nodeChecks_of_five (s := nodeShift 5) rfl oballGroupP5N4G0 oballGroupP5N4G1 oballGroupP5N4G2
      oballGroupP5N4G3 oballGroupP5N4G4 oballOutputP5N4,
    nodeChecks_of_five (s := nodeShift 5) rfl oballGroupP5N5G0 oballGroupP5N5G1 oballGroupP5N5G2
      oballGroupP5N5G3 oballGroupP5N5G4 oballOutputP5N5,
    nodeChecks_of_five (s := nodeShift 5) rfl oballGroupP5N6G0 oballGroupP5N6G1 oballGroupP5N6G2
      oballGroupP5N6G3 oballGroupP5N6G4 oballOutputP5N6,
    nodeChecks_of_five (s := nodeShift 5) rfl oballGroupP5N7G0 oballGroupP5N7G1 oballGroupP5N7G2
      oballGroupP5N7G3 oballGroupP5N7G4 oballOutputP5N7,
    nodeChecks_of_five (s := nodeShift 5) rfl oballGroupP5N8G0 oballGroupP5N8G1 oballGroupP5N8G2
      oballGroupP5N8G3 oballGroupP5N8G4 oballOutputP5N8,
    nodeChecks_of_five (s := nodeShift 5) rfl oballGroupP5N9G0 oballGroupP5N9G1 oballGroupP5N9G2
      oballGroupP5N9G3 oballGroupP5N9G4 oballOutputP5N9,
    nodeChecks_of_five (s := nodeShift 5) rfl oballGroupP5N10G0 oballGroupP5N10G1 oballGroupP5N10G2
      oballGroupP5N10G3 oballGroupP5N10G4 oballOutputP5N10,
    nodeChecks_of_five (s := nodeShift 5) rfl oballGroupP5N11G0 oballGroupP5N11G1 oballGroupP5N11G2
      oballGroupP5N11G3 oballGroupP5N11G4 oballOutputP5N11,
    nodeChecks_of_five (s := nodeShift 5) rfl oballGroupP5N12G0 oballGroupP5N12G1 oballGroupP5N12G2
      oballGroupP5N12G3 oballGroupP5N12G4 oballOutputP5N12,
    nodeChecks_of_five (s := nodeShift 5) rfl oballGroupP5N13G0 oballGroupP5N13G1 oballGroupP5N13G2
      oballGroupP5N13G3 oballGroupP5N13G4 oballOutputP5N13,
    nodeChecks_of_five (s := nodeShift 5) rfl oballGroupP5N14G0 oballGroupP5N14G1 oballGroupP5N14G2
      oballGroupP5N14G3 oballGroupP5N14G4 oballOutputP5N14,
    nodeChecks_of_five (s := nodeShift 5) rfl oballGroupP5N15G0 oballGroupP5N15G1 oballGroupP5N15G2
      oballGroupP5N15G3 oballGroupP5N15G4 oballOutputP5N15,
    nodeChecks_of_five (s := nodeShift 5) rfl oballGroupP5N16G0 oballGroupP5N16G1 oballGroupP5N16G2
      oballGroupP5N16G3 oballGroupP5N16G4 oballOutputP5N16,
    nodeChecks_of_five (s := nodeShift 5) rfl oballGroupP5N17G0 oballGroupP5N17G1 oballGroupP5N17G2
      oballGroupP5N17G3 oballGroupP5N17G4 oballOutputP5N17,
    nodeChecks_of_five (s := nodeShift 5) rfl oballGroupP5N18G0 oballGroupP5N18G1 oballGroupP5N18G2
      oballGroupP5N18G3 oballGroupP5N18G4 oballOutputP5N18,
    nodeChecks_of_five (s := nodeShift 5) rfl oballGroupP5N19G0 oballGroupP5N19G1 oballGroupP5N19G2
      oballGroupP5N19G3 oballGroupP5N19G4 oballOutputP5N19,
    nodeChecks_of_five (s := nodeShift 5) rfl oballGroupP5N20G0 oballGroupP5N20G1 oballGroupP5N20G2
      oballGroupP5N20G3 oballGroupP5N20G4 oballOutputP5N20,
    nodeChecks_of_five (s := nodeShift 5) rfl oballGroupP5N21G0 oballGroupP5N21G1 oballGroupP5N21G2
      oballGroupP5N21G3 oballGroupP5N21G4 oballOutputP5N21,
    nodeChecks_of_five (s := nodeShift 5) rfl oballGroupP5N22G0 oballGroupP5N22G1 oballGroupP5N22G2
      oballGroupP5N22G3 oballGroupP5N22G4 oballOutputP5N22,
    nodeChecks_of_five (s := nodeShift 5) rfl oballGroupP5N23G0 oballGroupP5N23G1 oballGroupP5N23G2
      oballGroupP5N23G3 oballGroupP5N23G4 oballOutputP5N23,
    nodeChecks_of_five (s := nodeShift 5) rfl oballGroupP5N24G0 oballGroupP5N24G1 oballGroupP5N24G2
      oballGroupP5N24G3 oballGroupP5N24G4 oballOutputP5N24,
    nodeChecks_of_five (s := nodeShift 5) rfl oballGroupP5N25G0 oballGroupP5N25G1 oballGroupP5N25G2
      oballGroupP5N25G3 oballGroupP5N25G4 oballOutputP5N25,
    nodeChecks_of_five (s := nodeShift 5) rfl oballGroupP5N26G0 oballGroupP5N26G1 oballGroupP5N26G2
      oballGroupP5N26G3 oballGroupP5N26G4 oballOutputP5N26,
    nodeChecks_of_five (s := nodeShift 5) rfl oballGroupP5N27G0 oballGroupP5N27G1 oballGroupP5N27G2
      oballGroupP5N27G3 oballGroupP5N27G4 oballOutputP5N27,
    nodeChecks_of_five (s := nodeShift 5) rfl oballGroupP5N28G0 oballGroupP5N28G1 oballGroupP5N28G2
      oballGroupP5N28G3 oballGroupP5N28G4 oballOutputP5N28,
    nodeChecks_of_five (s := nodeShift 5) rfl oballGroupP5N29G0 oballGroupP5N29G1 oballGroupP5N29G2
      oballGroupP5N29G3 oballGroupP5N29G4 oballOutputP5N29,
    nodeChecks_of_five (s := nodeShift 5) rfl oballGroupP5N30G0 oballGroupP5N30G1 oballGroupP5N30G2
      oballGroupP5N30G3 oballGroupP5N30G4 oballOutputP5N30,
    nodeChecks_of_five (s := nodeShift 5) rfl oballGroupP5N31G0 oballGroupP5N31G1 oballGroupP5N31G2
      oballGroupP5N31G3 oballGroupP5N31G4 oballOutputP5N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `5`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP5G0 : ℕ := kernel_nat% (panelSumNat 5 0 oballPanelOutP5)

/-- The literal of the block `0` of panel `5` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP5G0 :
    (oballPanelSumP5G0 : ℤ) = panelSumInt 5 0 oballPanelOutP5 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `5`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP5G1 : ℕ := kernel_nat% (panelSumNat 5 1 oballPanelOutP5)

/-- The literal of the block `1` of panel `5` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP5G1 :
    (oballPanelSumP5G1 : ℤ) = panelSumInt 5 1 oballPanelOutP5 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `5`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP5G2 : ℕ := kernel_nat% (panelSumNat 5 2 oballPanelOutP5)

/-- The literal of the block `2` of panel `5` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP5G2 :
    (oballPanelSumP5G2 : ℤ) = panelSumInt 5 2 oballPanelOutP5 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `5`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP5G3 : ℕ := kernel_nat% (panelSumNat 5 3 oballPanelOutP5)

/-- The literal of the block `3` of panel `5` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP5G3 :
    (oballPanelSumP5G3 : ℤ) = panelSumInt 5 3 oballPanelOutP5 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `5`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP5G4 : ℕ := kernel_nat% (panelSumNat 5 4 oballPanelOutP5)

/-- The literal of the block `4` of panel `5` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP5G4 :
    (oballPanelSumP5G4 : ℤ) = panelSumInt 5 4 oballPanelOutP5 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `5`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP5 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP5G0, oballPanelSumP5G1, oballPanelSumP5G2, oballPanelSumP5G3,
    oballPanelSumP5G4] g 0

/-- **The sums of the rule on panel `5`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 5` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP5 : ∀ g < 5, (oballPanelSumsP5 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 5 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 5 g fun i hi ↦ (oballPanelChecksP5 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP5G0, oballPanelSumEqP5G1, oballPanelSumEqP5G2, oballPanelSumEqP5G3,
    oballPanelSumEqP5G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
