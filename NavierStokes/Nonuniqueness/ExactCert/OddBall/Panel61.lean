/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P61Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P61Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P61Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P61Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P61Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P61Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P61Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P61Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `61`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `61` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP61` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP61` (one example): `NodeChecks 61 i (oballPanelOutP61 i)` for `i < 32`.
* `oballPanelSumP61G<g>`, `oballPanelSumEqP61G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP61`, `oballPanelPairSumP61` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 61` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 61` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP61N<i>G<g>`,
`oballOutputP61N<i>` of the node modules `P61Q0.lean` to `P61Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `61`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP61 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP61N0, oballOutP61N1, oballOutP61N2, oballOutP61N3, oballOutP61N4,
    oballOutP61N5, oballOutP61N6, oballOutP61N7, oballOutP61N8, oballOutP61N9,
    oballOutP61N10, oballOutP61N11, oballOutP61N12, oballOutP61N13, oballOutP61N14,
    oballOutP61N15, oballOutP61N16, oballOutP61N17, oballOutP61N18, oballOutP61N19,
    oballOutP61N20, oballOutP61N21, oballOutP61N22, oballOutP61N23, oballOutP61N24,
    oballOutP61N25, oballOutP61N26, oballOutP61N27, oballOutP61N28, oballOutP61N29,
    oballOutP61N30, oballOutP61N31] i 0

/-- **Every node of panel `61` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP61 : ∀ i < 32, NodeChecks 61 i (oballPanelOutP61 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 61) rfl oballGroupP61N0G0 oballGroupP61N0G1 oballGroupP61N0G2
      oballGroupP61N0G3 oballGroupP61N0G4 oballOutputP61N0,
    nodeChecks_of_five (s := nodeShift 61) rfl oballGroupP61N1G0 oballGroupP61N1G1 oballGroupP61N1G2
      oballGroupP61N1G3 oballGroupP61N1G4 oballOutputP61N1,
    nodeChecks_of_five (s := nodeShift 61) rfl oballGroupP61N2G0 oballGroupP61N2G1 oballGroupP61N2G2
      oballGroupP61N2G3 oballGroupP61N2G4 oballOutputP61N2,
    nodeChecks_of_five (s := nodeShift 61) rfl oballGroupP61N3G0 oballGroupP61N3G1 oballGroupP61N3G2
      oballGroupP61N3G3 oballGroupP61N3G4 oballOutputP61N3,
    nodeChecks_of_five (s := nodeShift 61) rfl oballGroupP61N4G0 oballGroupP61N4G1 oballGroupP61N4G2
      oballGroupP61N4G3 oballGroupP61N4G4 oballOutputP61N4,
    nodeChecks_of_five (s := nodeShift 61) rfl oballGroupP61N5G0 oballGroupP61N5G1 oballGroupP61N5G2
      oballGroupP61N5G3 oballGroupP61N5G4 oballOutputP61N5,
    nodeChecks_of_five (s := nodeShift 61) rfl oballGroupP61N6G0 oballGroupP61N6G1 oballGroupP61N6G2
      oballGroupP61N6G3 oballGroupP61N6G4 oballOutputP61N6,
    nodeChecks_of_five (s := nodeShift 61) rfl oballGroupP61N7G0 oballGroupP61N7G1 oballGroupP61N7G2
      oballGroupP61N7G3 oballGroupP61N7G4 oballOutputP61N7,
    nodeChecks_of_five (s := nodeShift 61) rfl oballGroupP61N8G0 oballGroupP61N8G1 oballGroupP61N8G2
      oballGroupP61N8G3 oballGroupP61N8G4 oballOutputP61N8,
    nodeChecks_of_five (s := nodeShift 61) rfl oballGroupP61N9G0 oballGroupP61N9G1 oballGroupP61N9G2
      oballGroupP61N9G3 oballGroupP61N9G4 oballOutputP61N9,
    nodeChecks_of_five (s := nodeShift 61) rfl oballGroupP61N10G0 oballGroupP61N10G1
      oballGroupP61N10G2 oballGroupP61N10G3 oballGroupP61N10G4 oballOutputP61N10,
    nodeChecks_of_five (s := nodeShift 61) rfl oballGroupP61N11G0 oballGroupP61N11G1
      oballGroupP61N11G2 oballGroupP61N11G3 oballGroupP61N11G4 oballOutputP61N11,
    nodeChecks_of_five (s := nodeShift 61) rfl oballGroupP61N12G0 oballGroupP61N12G1
      oballGroupP61N12G2 oballGroupP61N12G3 oballGroupP61N12G4 oballOutputP61N12,
    nodeChecks_of_five (s := nodeShift 61) rfl oballGroupP61N13G0 oballGroupP61N13G1
      oballGroupP61N13G2 oballGroupP61N13G3 oballGroupP61N13G4 oballOutputP61N13,
    nodeChecks_of_five (s := nodeShift 61) rfl oballGroupP61N14G0 oballGroupP61N14G1
      oballGroupP61N14G2 oballGroupP61N14G3 oballGroupP61N14G4 oballOutputP61N14,
    nodeChecks_of_five (s := nodeShift 61) rfl oballGroupP61N15G0 oballGroupP61N15G1
      oballGroupP61N15G2 oballGroupP61N15G3 oballGroupP61N15G4 oballOutputP61N15,
    nodeChecks_of_five (s := nodeShift 61) rfl oballGroupP61N16G0 oballGroupP61N16G1
      oballGroupP61N16G2 oballGroupP61N16G3 oballGroupP61N16G4 oballOutputP61N16,
    nodeChecks_of_five (s := nodeShift 61) rfl oballGroupP61N17G0 oballGroupP61N17G1
      oballGroupP61N17G2 oballGroupP61N17G3 oballGroupP61N17G4 oballOutputP61N17,
    nodeChecks_of_five (s := nodeShift 61) rfl oballGroupP61N18G0 oballGroupP61N18G1
      oballGroupP61N18G2 oballGroupP61N18G3 oballGroupP61N18G4 oballOutputP61N18,
    nodeChecks_of_five (s := nodeShift 61) rfl oballGroupP61N19G0 oballGroupP61N19G1
      oballGroupP61N19G2 oballGroupP61N19G3 oballGroupP61N19G4 oballOutputP61N19,
    nodeChecks_of_five (s := nodeShift 61) rfl oballGroupP61N20G0 oballGroupP61N20G1
      oballGroupP61N20G2 oballGroupP61N20G3 oballGroupP61N20G4 oballOutputP61N20,
    nodeChecks_of_five (s := nodeShift 61) rfl oballGroupP61N21G0 oballGroupP61N21G1
      oballGroupP61N21G2 oballGroupP61N21G3 oballGroupP61N21G4 oballOutputP61N21,
    nodeChecks_of_five (s := nodeShift 61) rfl oballGroupP61N22G0 oballGroupP61N22G1
      oballGroupP61N22G2 oballGroupP61N22G3 oballGroupP61N22G4 oballOutputP61N22,
    nodeChecks_of_five (s := nodeShift 61) rfl oballGroupP61N23G0 oballGroupP61N23G1
      oballGroupP61N23G2 oballGroupP61N23G3 oballGroupP61N23G4 oballOutputP61N23,
    nodeChecks_of_five (s := nodeShift 61) rfl oballGroupP61N24G0 oballGroupP61N24G1
      oballGroupP61N24G2 oballGroupP61N24G3 oballGroupP61N24G4 oballOutputP61N24,
    nodeChecks_of_five (s := nodeShift 61) rfl oballGroupP61N25G0 oballGroupP61N25G1
      oballGroupP61N25G2 oballGroupP61N25G3 oballGroupP61N25G4 oballOutputP61N25,
    nodeChecks_of_five (s := nodeShift 61) rfl oballGroupP61N26G0 oballGroupP61N26G1
      oballGroupP61N26G2 oballGroupP61N26G3 oballGroupP61N26G4 oballOutputP61N26,
    nodeChecks_of_five (s := nodeShift 61) rfl oballGroupP61N27G0 oballGroupP61N27G1
      oballGroupP61N27G2 oballGroupP61N27G3 oballGroupP61N27G4 oballOutputP61N27,
    nodeChecks_of_five (s := nodeShift 61) rfl oballGroupP61N28G0 oballGroupP61N28G1
      oballGroupP61N28G2 oballGroupP61N28G3 oballGroupP61N28G4 oballOutputP61N28,
    nodeChecks_of_five (s := nodeShift 61) rfl oballGroupP61N29G0 oballGroupP61N29G1
      oballGroupP61N29G2 oballGroupP61N29G3 oballGroupP61N29G4 oballOutputP61N29,
    nodeChecks_of_five (s := nodeShift 61) rfl oballGroupP61N30G0 oballGroupP61N30G1
      oballGroupP61N30G2 oballGroupP61N30G3 oballGroupP61N30G4 oballOutputP61N30,
    nodeChecks_of_five (s := nodeShift 61) rfl oballGroupP61N31G0 oballGroupP61N31G1
      oballGroupP61N31G2 oballGroupP61N31G3 oballGroupP61N31G4 oballOutputP61N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `61`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP61G0 : ℕ := kernel_nat% (panelSumNat 61 0 oballPanelOutP61)

/-- The literal of the block `0` of panel `61` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP61G0 :
    (oballPanelSumP61G0 : ℤ) = panelSumInt 61 0 oballPanelOutP61 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `61`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP61G1 : ℕ := kernel_nat% (panelSumNat 61 1 oballPanelOutP61)

/-- The literal of the block `1` of panel `61` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP61G1 :
    (oballPanelSumP61G1 : ℤ) = panelSumInt 61 1 oballPanelOutP61 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `61`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP61G2 : ℕ := kernel_nat% (panelSumNat 61 2 oballPanelOutP61)

/-- The literal of the block `2` of panel `61` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP61G2 :
    (oballPanelSumP61G2 : ℤ) = panelSumInt 61 2 oballPanelOutP61 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `61`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP61G3 : ℕ := kernel_nat% (panelSumNat 61 3 oballPanelOutP61)

/-- The literal of the block `3` of panel `61` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP61G3 :
    (oballPanelSumP61G3 : ℤ) = panelSumInt 61 3 oballPanelOutP61 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `61`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP61G4 : ℕ := kernel_nat% (panelSumNat 61 4 oballPanelOutP61)

/-- The literal of the block `4` of panel `61` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP61G4 :
    (oballPanelSumP61G4 : ℤ) = panelSumInt 61 4 oballPanelOutP61 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `61`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP61 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP61G0, oballPanelSumP61G1, oballPanelSumP61G2, oballPanelSumP61G3,
    oballPanelSumP61G4] g 0

/-- **The sums of the rule on panel `61`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 61` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP61 : ∀ g < 5, (oballPanelSumsP61 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 61 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 61 g fun i hi ↦ (oballPanelChecksP61 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP61G0, oballPanelSumEqP61G1, oballPanelSumEqP61G2,
    oballPanelSumEqP61G3, oballPanelSumEqP61G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
