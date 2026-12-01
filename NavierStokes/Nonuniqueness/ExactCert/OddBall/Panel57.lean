/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P57Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P57Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P57Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P57Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P57Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P57Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P57Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P57Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `57`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `57` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP57` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP57` (one example): `NodeChecks 57 i (oballPanelOutP57 i)` for `i < 32`.
* `oballPanelSumP57G<g>`, `oballPanelSumEqP57G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP57`, `oballPanelPairSumP57` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 57` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 57` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP57N<i>G<g>`,
`oballOutputP57N<i>` of the node modules `P57Q0.lean` to `P57Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `57`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP57 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP57N0, oballOutP57N1, oballOutP57N2, oballOutP57N3, oballOutP57N4,
    oballOutP57N5, oballOutP57N6, oballOutP57N7, oballOutP57N8, oballOutP57N9,
    oballOutP57N10, oballOutP57N11, oballOutP57N12, oballOutP57N13, oballOutP57N14,
    oballOutP57N15, oballOutP57N16, oballOutP57N17, oballOutP57N18, oballOutP57N19,
    oballOutP57N20, oballOutP57N21, oballOutP57N22, oballOutP57N23, oballOutP57N24,
    oballOutP57N25, oballOutP57N26, oballOutP57N27, oballOutP57N28, oballOutP57N29,
    oballOutP57N30, oballOutP57N31] i 0

/-- **Every node of panel `57` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP57 : ∀ i < 32, NodeChecks 57 i (oballPanelOutP57 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 57) rfl oballGroupP57N0G0 oballGroupP57N0G1 oballGroupP57N0G2
      oballGroupP57N0G3 oballGroupP57N0G4 oballOutputP57N0,
    nodeChecks_of_five (s := nodeShift 57) rfl oballGroupP57N1G0 oballGroupP57N1G1 oballGroupP57N1G2
      oballGroupP57N1G3 oballGroupP57N1G4 oballOutputP57N1,
    nodeChecks_of_five (s := nodeShift 57) rfl oballGroupP57N2G0 oballGroupP57N2G1 oballGroupP57N2G2
      oballGroupP57N2G3 oballGroupP57N2G4 oballOutputP57N2,
    nodeChecks_of_five (s := nodeShift 57) rfl oballGroupP57N3G0 oballGroupP57N3G1 oballGroupP57N3G2
      oballGroupP57N3G3 oballGroupP57N3G4 oballOutputP57N3,
    nodeChecks_of_five (s := nodeShift 57) rfl oballGroupP57N4G0 oballGroupP57N4G1 oballGroupP57N4G2
      oballGroupP57N4G3 oballGroupP57N4G4 oballOutputP57N4,
    nodeChecks_of_five (s := nodeShift 57) rfl oballGroupP57N5G0 oballGroupP57N5G1 oballGroupP57N5G2
      oballGroupP57N5G3 oballGroupP57N5G4 oballOutputP57N5,
    nodeChecks_of_five (s := nodeShift 57) rfl oballGroupP57N6G0 oballGroupP57N6G1 oballGroupP57N6G2
      oballGroupP57N6G3 oballGroupP57N6G4 oballOutputP57N6,
    nodeChecks_of_five (s := nodeShift 57) rfl oballGroupP57N7G0 oballGroupP57N7G1 oballGroupP57N7G2
      oballGroupP57N7G3 oballGroupP57N7G4 oballOutputP57N7,
    nodeChecks_of_five (s := nodeShift 57) rfl oballGroupP57N8G0 oballGroupP57N8G1 oballGroupP57N8G2
      oballGroupP57N8G3 oballGroupP57N8G4 oballOutputP57N8,
    nodeChecks_of_five (s := nodeShift 57) rfl oballGroupP57N9G0 oballGroupP57N9G1 oballGroupP57N9G2
      oballGroupP57N9G3 oballGroupP57N9G4 oballOutputP57N9,
    nodeChecks_of_five (s := nodeShift 57) rfl oballGroupP57N10G0 oballGroupP57N10G1
      oballGroupP57N10G2 oballGroupP57N10G3 oballGroupP57N10G4 oballOutputP57N10,
    nodeChecks_of_five (s := nodeShift 57) rfl oballGroupP57N11G0 oballGroupP57N11G1
      oballGroupP57N11G2 oballGroupP57N11G3 oballGroupP57N11G4 oballOutputP57N11,
    nodeChecks_of_five (s := nodeShift 57) rfl oballGroupP57N12G0 oballGroupP57N12G1
      oballGroupP57N12G2 oballGroupP57N12G3 oballGroupP57N12G4 oballOutputP57N12,
    nodeChecks_of_five (s := nodeShift 57) rfl oballGroupP57N13G0 oballGroupP57N13G1
      oballGroupP57N13G2 oballGroupP57N13G3 oballGroupP57N13G4 oballOutputP57N13,
    nodeChecks_of_five (s := nodeShift 57) rfl oballGroupP57N14G0 oballGroupP57N14G1
      oballGroupP57N14G2 oballGroupP57N14G3 oballGroupP57N14G4 oballOutputP57N14,
    nodeChecks_of_five (s := nodeShift 57) rfl oballGroupP57N15G0 oballGroupP57N15G1
      oballGroupP57N15G2 oballGroupP57N15G3 oballGroupP57N15G4 oballOutputP57N15,
    nodeChecks_of_five (s := nodeShift 57) rfl oballGroupP57N16G0 oballGroupP57N16G1
      oballGroupP57N16G2 oballGroupP57N16G3 oballGroupP57N16G4 oballOutputP57N16,
    nodeChecks_of_five (s := nodeShift 57) rfl oballGroupP57N17G0 oballGroupP57N17G1
      oballGroupP57N17G2 oballGroupP57N17G3 oballGroupP57N17G4 oballOutputP57N17,
    nodeChecks_of_five (s := nodeShift 57) rfl oballGroupP57N18G0 oballGroupP57N18G1
      oballGroupP57N18G2 oballGroupP57N18G3 oballGroupP57N18G4 oballOutputP57N18,
    nodeChecks_of_five (s := nodeShift 57) rfl oballGroupP57N19G0 oballGroupP57N19G1
      oballGroupP57N19G2 oballGroupP57N19G3 oballGroupP57N19G4 oballOutputP57N19,
    nodeChecks_of_five (s := nodeShift 57) rfl oballGroupP57N20G0 oballGroupP57N20G1
      oballGroupP57N20G2 oballGroupP57N20G3 oballGroupP57N20G4 oballOutputP57N20,
    nodeChecks_of_five (s := nodeShift 57) rfl oballGroupP57N21G0 oballGroupP57N21G1
      oballGroupP57N21G2 oballGroupP57N21G3 oballGroupP57N21G4 oballOutputP57N21,
    nodeChecks_of_five (s := nodeShift 57) rfl oballGroupP57N22G0 oballGroupP57N22G1
      oballGroupP57N22G2 oballGroupP57N22G3 oballGroupP57N22G4 oballOutputP57N22,
    nodeChecks_of_five (s := nodeShift 57) rfl oballGroupP57N23G0 oballGroupP57N23G1
      oballGroupP57N23G2 oballGroupP57N23G3 oballGroupP57N23G4 oballOutputP57N23,
    nodeChecks_of_five (s := nodeShift 57) rfl oballGroupP57N24G0 oballGroupP57N24G1
      oballGroupP57N24G2 oballGroupP57N24G3 oballGroupP57N24G4 oballOutputP57N24,
    nodeChecks_of_five (s := nodeShift 57) rfl oballGroupP57N25G0 oballGroupP57N25G1
      oballGroupP57N25G2 oballGroupP57N25G3 oballGroupP57N25G4 oballOutputP57N25,
    nodeChecks_of_five (s := nodeShift 57) rfl oballGroupP57N26G0 oballGroupP57N26G1
      oballGroupP57N26G2 oballGroupP57N26G3 oballGroupP57N26G4 oballOutputP57N26,
    nodeChecks_of_five (s := nodeShift 57) rfl oballGroupP57N27G0 oballGroupP57N27G1
      oballGroupP57N27G2 oballGroupP57N27G3 oballGroupP57N27G4 oballOutputP57N27,
    nodeChecks_of_five (s := nodeShift 57) rfl oballGroupP57N28G0 oballGroupP57N28G1
      oballGroupP57N28G2 oballGroupP57N28G3 oballGroupP57N28G4 oballOutputP57N28,
    nodeChecks_of_five (s := nodeShift 57) rfl oballGroupP57N29G0 oballGroupP57N29G1
      oballGroupP57N29G2 oballGroupP57N29G3 oballGroupP57N29G4 oballOutputP57N29,
    nodeChecks_of_five (s := nodeShift 57) rfl oballGroupP57N30G0 oballGroupP57N30G1
      oballGroupP57N30G2 oballGroupP57N30G3 oballGroupP57N30G4 oballOutputP57N30,
    nodeChecks_of_five (s := nodeShift 57) rfl oballGroupP57N31G0 oballGroupP57N31G1
      oballGroupP57N31G2 oballGroupP57N31G3 oballGroupP57N31G4 oballOutputP57N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `57`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP57G0 : ℕ := kernel_nat% (panelSumNat 57 0 oballPanelOutP57)

/-- The literal of the block `0` of panel `57` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP57G0 :
    (oballPanelSumP57G0 : ℤ) = panelSumInt 57 0 oballPanelOutP57 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `57`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP57G1 : ℕ := kernel_nat% (panelSumNat 57 1 oballPanelOutP57)

/-- The literal of the block `1` of panel `57` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP57G1 :
    (oballPanelSumP57G1 : ℤ) = panelSumInt 57 1 oballPanelOutP57 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `57`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP57G2 : ℕ := kernel_nat% (panelSumNat 57 2 oballPanelOutP57)

/-- The literal of the block `2` of panel `57` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP57G2 :
    (oballPanelSumP57G2 : ℤ) = panelSumInt 57 2 oballPanelOutP57 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `57`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP57G3 : ℕ := kernel_nat% (panelSumNat 57 3 oballPanelOutP57)

/-- The literal of the block `3` of panel `57` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP57G3 :
    (oballPanelSumP57G3 : ℤ) = panelSumInt 57 3 oballPanelOutP57 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `57`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP57G4 : ℕ := kernel_nat% (panelSumNat 57 4 oballPanelOutP57)

/-- The literal of the block `4` of panel `57` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP57G4 :
    (oballPanelSumP57G4 : ℤ) = panelSumInt 57 4 oballPanelOutP57 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `57`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP57 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP57G0, oballPanelSumP57G1, oballPanelSumP57G2, oballPanelSumP57G3,
    oballPanelSumP57G4] g 0

/-- **The sums of the rule on panel `57`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 57` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP57 : ∀ g < 5, (oballPanelSumsP57 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 57 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 57 g fun i hi ↦ (oballPanelChecksP57 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP57G0, oballPanelSumEqP57G1, oballPanelSumEqP57G2,
    oballPanelSumEqP57G3, oballPanelSumEqP57G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
