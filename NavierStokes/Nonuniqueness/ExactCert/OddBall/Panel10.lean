/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P10Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P10Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P10Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P10Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P10Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P10Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P10Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P10Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `10`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `10` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP10` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP10` (one example): `NodeChecks 10 i (oballPanelOutP10 i)` for `i < 32`.
* `oballPanelSumP10G<g>`, `oballPanelSumEqP10G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP10`, `oballPanelPairSumP10` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 10` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 10` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP10N<i>G<g>`,
`oballOutputP10N<i>` of the node modules `P10Q0.lean` to `P10Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `10`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP10 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP10N0, oballOutP10N1, oballOutP10N2, oballOutP10N3, oballOutP10N4,
    oballOutP10N5, oballOutP10N6, oballOutP10N7, oballOutP10N8, oballOutP10N9,
    oballOutP10N10, oballOutP10N11, oballOutP10N12, oballOutP10N13, oballOutP10N14,
    oballOutP10N15, oballOutP10N16, oballOutP10N17, oballOutP10N18, oballOutP10N19,
    oballOutP10N20, oballOutP10N21, oballOutP10N22, oballOutP10N23, oballOutP10N24,
    oballOutP10N25, oballOutP10N26, oballOutP10N27, oballOutP10N28, oballOutP10N29,
    oballOutP10N30, oballOutP10N31] i 0

/-- **Every node of panel `10` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP10 : ∀ i < 32, NodeChecks 10 i (oballPanelOutP10 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 10) rfl oballGroupP10N0G0 oballGroupP10N0G1 oballGroupP10N0G2
      oballGroupP10N0G3 oballGroupP10N0G4 oballOutputP10N0,
    nodeChecks_of_five (s := nodeShift 10) rfl oballGroupP10N1G0 oballGroupP10N1G1 oballGroupP10N1G2
      oballGroupP10N1G3 oballGroupP10N1G4 oballOutputP10N1,
    nodeChecks_of_five (s := nodeShift 10) rfl oballGroupP10N2G0 oballGroupP10N2G1 oballGroupP10N2G2
      oballGroupP10N2G3 oballGroupP10N2G4 oballOutputP10N2,
    nodeChecks_of_five (s := nodeShift 10) rfl oballGroupP10N3G0 oballGroupP10N3G1 oballGroupP10N3G2
      oballGroupP10N3G3 oballGroupP10N3G4 oballOutputP10N3,
    nodeChecks_of_five (s := nodeShift 10) rfl oballGroupP10N4G0 oballGroupP10N4G1 oballGroupP10N4G2
      oballGroupP10N4G3 oballGroupP10N4G4 oballOutputP10N4,
    nodeChecks_of_five (s := nodeShift 10) rfl oballGroupP10N5G0 oballGroupP10N5G1 oballGroupP10N5G2
      oballGroupP10N5G3 oballGroupP10N5G4 oballOutputP10N5,
    nodeChecks_of_five (s := nodeShift 10) rfl oballGroupP10N6G0 oballGroupP10N6G1 oballGroupP10N6G2
      oballGroupP10N6G3 oballGroupP10N6G4 oballOutputP10N6,
    nodeChecks_of_five (s := nodeShift 10) rfl oballGroupP10N7G0 oballGroupP10N7G1 oballGroupP10N7G2
      oballGroupP10N7G3 oballGroupP10N7G4 oballOutputP10N7,
    nodeChecks_of_five (s := nodeShift 10) rfl oballGroupP10N8G0 oballGroupP10N8G1 oballGroupP10N8G2
      oballGroupP10N8G3 oballGroupP10N8G4 oballOutputP10N8,
    nodeChecks_of_five (s := nodeShift 10) rfl oballGroupP10N9G0 oballGroupP10N9G1 oballGroupP10N9G2
      oballGroupP10N9G3 oballGroupP10N9G4 oballOutputP10N9,
    nodeChecks_of_five (s := nodeShift 10) rfl oballGroupP10N10G0 oballGroupP10N10G1
      oballGroupP10N10G2 oballGroupP10N10G3 oballGroupP10N10G4 oballOutputP10N10,
    nodeChecks_of_five (s := nodeShift 10) rfl oballGroupP10N11G0 oballGroupP10N11G1
      oballGroupP10N11G2 oballGroupP10N11G3 oballGroupP10N11G4 oballOutputP10N11,
    nodeChecks_of_five (s := nodeShift 10) rfl oballGroupP10N12G0 oballGroupP10N12G1
      oballGroupP10N12G2 oballGroupP10N12G3 oballGroupP10N12G4 oballOutputP10N12,
    nodeChecks_of_five (s := nodeShift 10) rfl oballGroupP10N13G0 oballGroupP10N13G1
      oballGroupP10N13G2 oballGroupP10N13G3 oballGroupP10N13G4 oballOutputP10N13,
    nodeChecks_of_five (s := nodeShift 10) rfl oballGroupP10N14G0 oballGroupP10N14G1
      oballGroupP10N14G2 oballGroupP10N14G3 oballGroupP10N14G4 oballOutputP10N14,
    nodeChecks_of_five (s := nodeShift 10) rfl oballGroupP10N15G0 oballGroupP10N15G1
      oballGroupP10N15G2 oballGroupP10N15G3 oballGroupP10N15G4 oballOutputP10N15,
    nodeChecks_of_five (s := nodeShift 10) rfl oballGroupP10N16G0 oballGroupP10N16G1
      oballGroupP10N16G2 oballGroupP10N16G3 oballGroupP10N16G4 oballOutputP10N16,
    nodeChecks_of_five (s := nodeShift 10) rfl oballGroupP10N17G0 oballGroupP10N17G1
      oballGroupP10N17G2 oballGroupP10N17G3 oballGroupP10N17G4 oballOutputP10N17,
    nodeChecks_of_five (s := nodeShift 10) rfl oballGroupP10N18G0 oballGroupP10N18G1
      oballGroupP10N18G2 oballGroupP10N18G3 oballGroupP10N18G4 oballOutputP10N18,
    nodeChecks_of_five (s := nodeShift 10) rfl oballGroupP10N19G0 oballGroupP10N19G1
      oballGroupP10N19G2 oballGroupP10N19G3 oballGroupP10N19G4 oballOutputP10N19,
    nodeChecks_of_five (s := nodeShift 10) rfl oballGroupP10N20G0 oballGroupP10N20G1
      oballGroupP10N20G2 oballGroupP10N20G3 oballGroupP10N20G4 oballOutputP10N20,
    nodeChecks_of_five (s := nodeShift 10) rfl oballGroupP10N21G0 oballGroupP10N21G1
      oballGroupP10N21G2 oballGroupP10N21G3 oballGroupP10N21G4 oballOutputP10N21,
    nodeChecks_of_five (s := nodeShift 10) rfl oballGroupP10N22G0 oballGroupP10N22G1
      oballGroupP10N22G2 oballGroupP10N22G3 oballGroupP10N22G4 oballOutputP10N22,
    nodeChecks_of_five (s := nodeShift 10) rfl oballGroupP10N23G0 oballGroupP10N23G1
      oballGroupP10N23G2 oballGroupP10N23G3 oballGroupP10N23G4 oballOutputP10N23,
    nodeChecks_of_five (s := nodeShift 10) rfl oballGroupP10N24G0 oballGroupP10N24G1
      oballGroupP10N24G2 oballGroupP10N24G3 oballGroupP10N24G4 oballOutputP10N24,
    nodeChecks_of_five (s := nodeShift 10) rfl oballGroupP10N25G0 oballGroupP10N25G1
      oballGroupP10N25G2 oballGroupP10N25G3 oballGroupP10N25G4 oballOutputP10N25,
    nodeChecks_of_five (s := nodeShift 10) rfl oballGroupP10N26G0 oballGroupP10N26G1
      oballGroupP10N26G2 oballGroupP10N26G3 oballGroupP10N26G4 oballOutputP10N26,
    nodeChecks_of_five (s := nodeShift 10) rfl oballGroupP10N27G0 oballGroupP10N27G1
      oballGroupP10N27G2 oballGroupP10N27G3 oballGroupP10N27G4 oballOutputP10N27,
    nodeChecks_of_five (s := nodeShift 10) rfl oballGroupP10N28G0 oballGroupP10N28G1
      oballGroupP10N28G2 oballGroupP10N28G3 oballGroupP10N28G4 oballOutputP10N28,
    nodeChecks_of_five (s := nodeShift 10) rfl oballGroupP10N29G0 oballGroupP10N29G1
      oballGroupP10N29G2 oballGroupP10N29G3 oballGroupP10N29G4 oballOutputP10N29,
    nodeChecks_of_five (s := nodeShift 10) rfl oballGroupP10N30G0 oballGroupP10N30G1
      oballGroupP10N30G2 oballGroupP10N30G3 oballGroupP10N30G4 oballOutputP10N30,
    nodeChecks_of_five (s := nodeShift 10) rfl oballGroupP10N31G0 oballGroupP10N31G1
      oballGroupP10N31G2 oballGroupP10N31G3 oballGroupP10N31G4 oballOutputP10N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `10`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP10G0 : ℕ := kernel_nat% (panelSumNat 10 0 oballPanelOutP10)

/-- The literal of the block `0` of panel `10` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP10G0 :
    (oballPanelSumP10G0 : ℤ) = panelSumInt 10 0 oballPanelOutP10 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `10`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP10G1 : ℕ := kernel_nat% (panelSumNat 10 1 oballPanelOutP10)

/-- The literal of the block `1` of panel `10` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP10G1 :
    (oballPanelSumP10G1 : ℤ) = panelSumInt 10 1 oballPanelOutP10 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `10`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP10G2 : ℕ := kernel_nat% (panelSumNat 10 2 oballPanelOutP10)

/-- The literal of the block `2` of panel `10` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP10G2 :
    (oballPanelSumP10G2 : ℤ) = panelSumInt 10 2 oballPanelOutP10 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `10`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP10G3 : ℕ := kernel_nat% (panelSumNat 10 3 oballPanelOutP10)

/-- The literal of the block `3` of panel `10` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP10G3 :
    (oballPanelSumP10G3 : ℤ) = panelSumInt 10 3 oballPanelOutP10 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `10`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP10G4 : ℕ := kernel_nat% (panelSumNat 10 4 oballPanelOutP10)

/-- The literal of the block `4` of panel `10` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP10G4 :
    (oballPanelSumP10G4 : ℤ) = panelSumInt 10 4 oballPanelOutP10 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `10`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP10 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP10G0, oballPanelSumP10G1, oballPanelSumP10G2, oballPanelSumP10G3,
    oballPanelSumP10G4] g 0

/-- **The sums of the rule on panel `10`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 10` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP10 : ∀ g < 5, (oballPanelSumsP10 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 10 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 10 g fun i hi ↦ (oballPanelChecksP10 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP10G0, oballPanelSumEqP10G1, oballPanelSumEqP10G2,
    oballPanelSumEqP10G3, oballPanelSumEqP10G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
