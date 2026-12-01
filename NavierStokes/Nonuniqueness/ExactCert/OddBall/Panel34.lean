/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P34Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P34Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P34Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P34Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P34Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P34Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P34Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P34Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `34`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `34` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP34` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP34` (one example): `NodeChecks 34 i (oballPanelOutP34 i)` for `i < 32`.
* `oballPanelSumP34G<g>`, `oballPanelSumEqP34G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP34`, `oballPanelPairSumP34` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 34` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 34` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP34N<i>G<g>`,
`oballOutputP34N<i>` of the node modules `P34Q0.lean` to `P34Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `34`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP34 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP34N0, oballOutP34N1, oballOutP34N2, oballOutP34N3, oballOutP34N4,
    oballOutP34N5, oballOutP34N6, oballOutP34N7, oballOutP34N8, oballOutP34N9,
    oballOutP34N10, oballOutP34N11, oballOutP34N12, oballOutP34N13, oballOutP34N14,
    oballOutP34N15, oballOutP34N16, oballOutP34N17, oballOutP34N18, oballOutP34N19,
    oballOutP34N20, oballOutP34N21, oballOutP34N22, oballOutP34N23, oballOutP34N24,
    oballOutP34N25, oballOutP34N26, oballOutP34N27, oballOutP34N28, oballOutP34N29,
    oballOutP34N30, oballOutP34N31] i 0

/-- **Every node of panel `34` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP34 : ∀ i < 32, NodeChecks 34 i (oballPanelOutP34 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 34) rfl oballGroupP34N0G0 oballGroupP34N0G1 oballGroupP34N0G2
      oballGroupP34N0G3 oballGroupP34N0G4 oballOutputP34N0,
    nodeChecks_of_five (s := nodeShift 34) rfl oballGroupP34N1G0 oballGroupP34N1G1 oballGroupP34N1G2
      oballGroupP34N1G3 oballGroupP34N1G4 oballOutputP34N1,
    nodeChecks_of_five (s := nodeShift 34) rfl oballGroupP34N2G0 oballGroupP34N2G1 oballGroupP34N2G2
      oballGroupP34N2G3 oballGroupP34N2G4 oballOutputP34N2,
    nodeChecks_of_five (s := nodeShift 34) rfl oballGroupP34N3G0 oballGroupP34N3G1 oballGroupP34N3G2
      oballGroupP34N3G3 oballGroupP34N3G4 oballOutputP34N3,
    nodeChecks_of_five (s := nodeShift 34) rfl oballGroupP34N4G0 oballGroupP34N4G1 oballGroupP34N4G2
      oballGroupP34N4G3 oballGroupP34N4G4 oballOutputP34N4,
    nodeChecks_of_five (s := nodeShift 34) rfl oballGroupP34N5G0 oballGroupP34N5G1 oballGroupP34N5G2
      oballGroupP34N5G3 oballGroupP34N5G4 oballOutputP34N5,
    nodeChecks_of_five (s := nodeShift 34) rfl oballGroupP34N6G0 oballGroupP34N6G1 oballGroupP34N6G2
      oballGroupP34N6G3 oballGroupP34N6G4 oballOutputP34N6,
    nodeChecks_of_five (s := nodeShift 34) rfl oballGroupP34N7G0 oballGroupP34N7G1 oballGroupP34N7G2
      oballGroupP34N7G3 oballGroupP34N7G4 oballOutputP34N7,
    nodeChecks_of_five (s := nodeShift 34) rfl oballGroupP34N8G0 oballGroupP34N8G1 oballGroupP34N8G2
      oballGroupP34N8G3 oballGroupP34N8G4 oballOutputP34N8,
    nodeChecks_of_five (s := nodeShift 34) rfl oballGroupP34N9G0 oballGroupP34N9G1 oballGroupP34N9G2
      oballGroupP34N9G3 oballGroupP34N9G4 oballOutputP34N9,
    nodeChecks_of_five (s := nodeShift 34) rfl oballGroupP34N10G0 oballGroupP34N10G1
      oballGroupP34N10G2 oballGroupP34N10G3 oballGroupP34N10G4 oballOutputP34N10,
    nodeChecks_of_five (s := nodeShift 34) rfl oballGroupP34N11G0 oballGroupP34N11G1
      oballGroupP34N11G2 oballGroupP34N11G3 oballGroupP34N11G4 oballOutputP34N11,
    nodeChecks_of_five (s := nodeShift 34) rfl oballGroupP34N12G0 oballGroupP34N12G1
      oballGroupP34N12G2 oballGroupP34N12G3 oballGroupP34N12G4 oballOutputP34N12,
    nodeChecks_of_five (s := nodeShift 34) rfl oballGroupP34N13G0 oballGroupP34N13G1
      oballGroupP34N13G2 oballGroupP34N13G3 oballGroupP34N13G4 oballOutputP34N13,
    nodeChecks_of_five (s := nodeShift 34) rfl oballGroupP34N14G0 oballGroupP34N14G1
      oballGroupP34N14G2 oballGroupP34N14G3 oballGroupP34N14G4 oballOutputP34N14,
    nodeChecks_of_five (s := nodeShift 34) rfl oballGroupP34N15G0 oballGroupP34N15G1
      oballGroupP34N15G2 oballGroupP34N15G3 oballGroupP34N15G4 oballOutputP34N15,
    nodeChecks_of_five (s := nodeShift 34) rfl oballGroupP34N16G0 oballGroupP34N16G1
      oballGroupP34N16G2 oballGroupP34N16G3 oballGroupP34N16G4 oballOutputP34N16,
    nodeChecks_of_five (s := nodeShift 34) rfl oballGroupP34N17G0 oballGroupP34N17G1
      oballGroupP34N17G2 oballGroupP34N17G3 oballGroupP34N17G4 oballOutputP34N17,
    nodeChecks_of_five (s := nodeShift 34) rfl oballGroupP34N18G0 oballGroupP34N18G1
      oballGroupP34N18G2 oballGroupP34N18G3 oballGroupP34N18G4 oballOutputP34N18,
    nodeChecks_of_five (s := nodeShift 34) rfl oballGroupP34N19G0 oballGroupP34N19G1
      oballGroupP34N19G2 oballGroupP34N19G3 oballGroupP34N19G4 oballOutputP34N19,
    nodeChecks_of_five (s := nodeShift 34) rfl oballGroupP34N20G0 oballGroupP34N20G1
      oballGroupP34N20G2 oballGroupP34N20G3 oballGroupP34N20G4 oballOutputP34N20,
    nodeChecks_of_five (s := nodeShift 34) rfl oballGroupP34N21G0 oballGroupP34N21G1
      oballGroupP34N21G2 oballGroupP34N21G3 oballGroupP34N21G4 oballOutputP34N21,
    nodeChecks_of_five (s := nodeShift 34) rfl oballGroupP34N22G0 oballGroupP34N22G1
      oballGroupP34N22G2 oballGroupP34N22G3 oballGroupP34N22G4 oballOutputP34N22,
    nodeChecks_of_five (s := nodeShift 34) rfl oballGroupP34N23G0 oballGroupP34N23G1
      oballGroupP34N23G2 oballGroupP34N23G3 oballGroupP34N23G4 oballOutputP34N23,
    nodeChecks_of_five (s := nodeShift 34) rfl oballGroupP34N24G0 oballGroupP34N24G1
      oballGroupP34N24G2 oballGroupP34N24G3 oballGroupP34N24G4 oballOutputP34N24,
    nodeChecks_of_five (s := nodeShift 34) rfl oballGroupP34N25G0 oballGroupP34N25G1
      oballGroupP34N25G2 oballGroupP34N25G3 oballGroupP34N25G4 oballOutputP34N25,
    nodeChecks_of_five (s := nodeShift 34) rfl oballGroupP34N26G0 oballGroupP34N26G1
      oballGroupP34N26G2 oballGroupP34N26G3 oballGroupP34N26G4 oballOutputP34N26,
    nodeChecks_of_five (s := nodeShift 34) rfl oballGroupP34N27G0 oballGroupP34N27G1
      oballGroupP34N27G2 oballGroupP34N27G3 oballGroupP34N27G4 oballOutputP34N27,
    nodeChecks_of_five (s := nodeShift 34) rfl oballGroupP34N28G0 oballGroupP34N28G1
      oballGroupP34N28G2 oballGroupP34N28G3 oballGroupP34N28G4 oballOutputP34N28,
    nodeChecks_of_five (s := nodeShift 34) rfl oballGroupP34N29G0 oballGroupP34N29G1
      oballGroupP34N29G2 oballGroupP34N29G3 oballGroupP34N29G4 oballOutputP34N29,
    nodeChecks_of_five (s := nodeShift 34) rfl oballGroupP34N30G0 oballGroupP34N30G1
      oballGroupP34N30G2 oballGroupP34N30G3 oballGroupP34N30G4 oballOutputP34N30,
    nodeChecks_of_five (s := nodeShift 34) rfl oballGroupP34N31G0 oballGroupP34N31G1
      oballGroupP34N31G2 oballGroupP34N31G3 oballGroupP34N31G4 oballOutputP34N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `34`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP34G0 : ℕ := kernel_nat% (panelSumNat 34 0 oballPanelOutP34)

/-- The literal of the block `0` of panel `34` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP34G0 :
    (oballPanelSumP34G0 : ℤ) = panelSumInt 34 0 oballPanelOutP34 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `34`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP34G1 : ℕ := kernel_nat% (panelSumNat 34 1 oballPanelOutP34)

/-- The literal of the block `1` of panel `34` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP34G1 :
    (oballPanelSumP34G1 : ℤ) = panelSumInt 34 1 oballPanelOutP34 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `34`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP34G2 : ℕ := kernel_nat% (panelSumNat 34 2 oballPanelOutP34)

/-- The literal of the block `2` of panel `34` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP34G2 :
    (oballPanelSumP34G2 : ℤ) = panelSumInt 34 2 oballPanelOutP34 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `34`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP34G3 : ℕ := kernel_nat% (panelSumNat 34 3 oballPanelOutP34)

/-- The literal of the block `3` of panel `34` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP34G3 :
    (oballPanelSumP34G3 : ℤ) = panelSumInt 34 3 oballPanelOutP34 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `34`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP34G4 : ℕ := kernel_nat% (panelSumNat 34 4 oballPanelOutP34)

/-- The literal of the block `4` of panel `34` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP34G4 :
    (oballPanelSumP34G4 : ℤ) = panelSumInt 34 4 oballPanelOutP34 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `34`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP34 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP34G0, oballPanelSumP34G1, oballPanelSumP34G2, oballPanelSumP34G3,
    oballPanelSumP34G4] g 0

/-- **The sums of the rule on panel `34`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 34` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP34 : ∀ g < 5, (oballPanelSumsP34 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 34 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 34 g fun i hi ↦ (oballPanelChecksP34 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP34G0, oballPanelSumEqP34G1, oballPanelSumEqP34G2,
    oballPanelSumEqP34G3, oballPanelSumEqP34G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
