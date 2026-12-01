/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P12Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P12Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P12Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P12Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P12Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P12Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P12Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P12Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `12`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `12` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP12` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP12` (one example): `NodeChecks 12 i (oballPanelOutP12 i)` for `i < 32`.
* `oballPanelSumP12G<g>`, `oballPanelSumEqP12G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP12`, `oballPanelPairSumP12` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 12` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 12` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP12N<i>G<g>`,
`oballOutputP12N<i>` of the node modules `P12Q0.lean` to `P12Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `12`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP12 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP12N0, oballOutP12N1, oballOutP12N2, oballOutP12N3, oballOutP12N4,
    oballOutP12N5, oballOutP12N6, oballOutP12N7, oballOutP12N8, oballOutP12N9,
    oballOutP12N10, oballOutP12N11, oballOutP12N12, oballOutP12N13, oballOutP12N14,
    oballOutP12N15, oballOutP12N16, oballOutP12N17, oballOutP12N18, oballOutP12N19,
    oballOutP12N20, oballOutP12N21, oballOutP12N22, oballOutP12N23, oballOutP12N24,
    oballOutP12N25, oballOutP12N26, oballOutP12N27, oballOutP12N28, oballOutP12N29,
    oballOutP12N30, oballOutP12N31] i 0

/-- **Every node of panel `12` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP12 : ∀ i < 32, NodeChecks 12 i (oballPanelOutP12 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 12) rfl oballGroupP12N0G0 oballGroupP12N0G1 oballGroupP12N0G2
      oballGroupP12N0G3 oballGroupP12N0G4 oballOutputP12N0,
    nodeChecks_of_five (s := nodeShift 12) rfl oballGroupP12N1G0 oballGroupP12N1G1 oballGroupP12N1G2
      oballGroupP12N1G3 oballGroupP12N1G4 oballOutputP12N1,
    nodeChecks_of_five (s := nodeShift 12) rfl oballGroupP12N2G0 oballGroupP12N2G1 oballGroupP12N2G2
      oballGroupP12N2G3 oballGroupP12N2G4 oballOutputP12N2,
    nodeChecks_of_five (s := nodeShift 12) rfl oballGroupP12N3G0 oballGroupP12N3G1 oballGroupP12N3G2
      oballGroupP12N3G3 oballGroupP12N3G4 oballOutputP12N3,
    nodeChecks_of_five (s := nodeShift 12) rfl oballGroupP12N4G0 oballGroupP12N4G1 oballGroupP12N4G2
      oballGroupP12N4G3 oballGroupP12N4G4 oballOutputP12N4,
    nodeChecks_of_five (s := nodeShift 12) rfl oballGroupP12N5G0 oballGroupP12N5G1 oballGroupP12N5G2
      oballGroupP12N5G3 oballGroupP12N5G4 oballOutputP12N5,
    nodeChecks_of_five (s := nodeShift 12) rfl oballGroupP12N6G0 oballGroupP12N6G1 oballGroupP12N6G2
      oballGroupP12N6G3 oballGroupP12N6G4 oballOutputP12N6,
    nodeChecks_of_five (s := nodeShift 12) rfl oballGroupP12N7G0 oballGroupP12N7G1 oballGroupP12N7G2
      oballGroupP12N7G3 oballGroupP12N7G4 oballOutputP12N7,
    nodeChecks_of_five (s := nodeShift 12) rfl oballGroupP12N8G0 oballGroupP12N8G1 oballGroupP12N8G2
      oballGroupP12N8G3 oballGroupP12N8G4 oballOutputP12N8,
    nodeChecks_of_five (s := nodeShift 12) rfl oballGroupP12N9G0 oballGroupP12N9G1 oballGroupP12N9G2
      oballGroupP12N9G3 oballGroupP12N9G4 oballOutputP12N9,
    nodeChecks_of_five (s := nodeShift 12) rfl oballGroupP12N10G0 oballGroupP12N10G1
      oballGroupP12N10G2 oballGroupP12N10G3 oballGroupP12N10G4 oballOutputP12N10,
    nodeChecks_of_five (s := nodeShift 12) rfl oballGroupP12N11G0 oballGroupP12N11G1
      oballGroupP12N11G2 oballGroupP12N11G3 oballGroupP12N11G4 oballOutputP12N11,
    nodeChecks_of_five (s := nodeShift 12) rfl oballGroupP12N12G0 oballGroupP12N12G1
      oballGroupP12N12G2 oballGroupP12N12G3 oballGroupP12N12G4 oballOutputP12N12,
    nodeChecks_of_five (s := nodeShift 12) rfl oballGroupP12N13G0 oballGroupP12N13G1
      oballGroupP12N13G2 oballGroupP12N13G3 oballGroupP12N13G4 oballOutputP12N13,
    nodeChecks_of_five (s := nodeShift 12) rfl oballGroupP12N14G0 oballGroupP12N14G1
      oballGroupP12N14G2 oballGroupP12N14G3 oballGroupP12N14G4 oballOutputP12N14,
    nodeChecks_of_five (s := nodeShift 12) rfl oballGroupP12N15G0 oballGroupP12N15G1
      oballGroupP12N15G2 oballGroupP12N15G3 oballGroupP12N15G4 oballOutputP12N15,
    nodeChecks_of_five (s := nodeShift 12) rfl oballGroupP12N16G0 oballGroupP12N16G1
      oballGroupP12N16G2 oballGroupP12N16G3 oballGroupP12N16G4 oballOutputP12N16,
    nodeChecks_of_five (s := nodeShift 12) rfl oballGroupP12N17G0 oballGroupP12N17G1
      oballGroupP12N17G2 oballGroupP12N17G3 oballGroupP12N17G4 oballOutputP12N17,
    nodeChecks_of_five (s := nodeShift 12) rfl oballGroupP12N18G0 oballGroupP12N18G1
      oballGroupP12N18G2 oballGroupP12N18G3 oballGroupP12N18G4 oballOutputP12N18,
    nodeChecks_of_five (s := nodeShift 12) rfl oballGroupP12N19G0 oballGroupP12N19G1
      oballGroupP12N19G2 oballGroupP12N19G3 oballGroupP12N19G4 oballOutputP12N19,
    nodeChecks_of_five (s := nodeShift 12) rfl oballGroupP12N20G0 oballGroupP12N20G1
      oballGroupP12N20G2 oballGroupP12N20G3 oballGroupP12N20G4 oballOutputP12N20,
    nodeChecks_of_five (s := nodeShift 12) rfl oballGroupP12N21G0 oballGroupP12N21G1
      oballGroupP12N21G2 oballGroupP12N21G3 oballGroupP12N21G4 oballOutputP12N21,
    nodeChecks_of_five (s := nodeShift 12) rfl oballGroupP12N22G0 oballGroupP12N22G1
      oballGroupP12N22G2 oballGroupP12N22G3 oballGroupP12N22G4 oballOutputP12N22,
    nodeChecks_of_five (s := nodeShift 12) rfl oballGroupP12N23G0 oballGroupP12N23G1
      oballGroupP12N23G2 oballGroupP12N23G3 oballGroupP12N23G4 oballOutputP12N23,
    nodeChecks_of_five (s := nodeShift 12) rfl oballGroupP12N24G0 oballGroupP12N24G1
      oballGroupP12N24G2 oballGroupP12N24G3 oballGroupP12N24G4 oballOutputP12N24,
    nodeChecks_of_five (s := nodeShift 12) rfl oballGroupP12N25G0 oballGroupP12N25G1
      oballGroupP12N25G2 oballGroupP12N25G3 oballGroupP12N25G4 oballOutputP12N25,
    nodeChecks_of_five (s := nodeShift 12) rfl oballGroupP12N26G0 oballGroupP12N26G1
      oballGroupP12N26G2 oballGroupP12N26G3 oballGroupP12N26G4 oballOutputP12N26,
    nodeChecks_of_five (s := nodeShift 12) rfl oballGroupP12N27G0 oballGroupP12N27G1
      oballGroupP12N27G2 oballGroupP12N27G3 oballGroupP12N27G4 oballOutputP12N27,
    nodeChecks_of_five (s := nodeShift 12) rfl oballGroupP12N28G0 oballGroupP12N28G1
      oballGroupP12N28G2 oballGroupP12N28G3 oballGroupP12N28G4 oballOutputP12N28,
    nodeChecks_of_five (s := nodeShift 12) rfl oballGroupP12N29G0 oballGroupP12N29G1
      oballGroupP12N29G2 oballGroupP12N29G3 oballGroupP12N29G4 oballOutputP12N29,
    nodeChecks_of_five (s := nodeShift 12) rfl oballGroupP12N30G0 oballGroupP12N30G1
      oballGroupP12N30G2 oballGroupP12N30G3 oballGroupP12N30G4 oballOutputP12N30,
    nodeChecks_of_five (s := nodeShift 12) rfl oballGroupP12N31G0 oballGroupP12N31G1
      oballGroupP12N31G2 oballGroupP12N31G3 oballGroupP12N31G4 oballOutputP12N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `12`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP12G0 : ℕ := kernel_nat% (panelSumNat 12 0 oballPanelOutP12)

/-- The literal of the block `0` of panel `12` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP12G0 :
    (oballPanelSumP12G0 : ℤ) = panelSumInt 12 0 oballPanelOutP12 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `12`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP12G1 : ℕ := kernel_nat% (panelSumNat 12 1 oballPanelOutP12)

/-- The literal of the block `1` of panel `12` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP12G1 :
    (oballPanelSumP12G1 : ℤ) = panelSumInt 12 1 oballPanelOutP12 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `12`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP12G2 : ℕ := kernel_nat% (panelSumNat 12 2 oballPanelOutP12)

/-- The literal of the block `2` of panel `12` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP12G2 :
    (oballPanelSumP12G2 : ℤ) = panelSumInt 12 2 oballPanelOutP12 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `12`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP12G3 : ℕ := kernel_nat% (panelSumNat 12 3 oballPanelOutP12)

/-- The literal of the block `3` of panel `12` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP12G3 :
    (oballPanelSumP12G3 : ℤ) = panelSumInt 12 3 oballPanelOutP12 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `12`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP12G4 : ℕ := kernel_nat% (panelSumNat 12 4 oballPanelOutP12)

/-- The literal of the block `4` of panel `12` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP12G4 :
    (oballPanelSumP12G4 : ℤ) = panelSumInt 12 4 oballPanelOutP12 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `12`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP12 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP12G0, oballPanelSumP12G1, oballPanelSumP12G2, oballPanelSumP12G3,
    oballPanelSumP12G4] g 0

/-- **The sums of the rule on panel `12`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 12` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP12 : ∀ g < 5, (oballPanelSumsP12 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 12 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 12 g fun i hi ↦ (oballPanelChecksP12 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP12G0, oballPanelSumEqP12G1, oballPanelSumEqP12G2,
    oballPanelSumEqP12G3, oballPanelSumEqP12G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
