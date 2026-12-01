/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P55Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P55Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P55Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P55Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P55Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P55Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P55Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P55Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `55`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `55` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP55` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP55` (one example): `NodeChecks 55 i (oballPanelOutP55 i)` for `i < 32`.
* `oballPanelSumP55G<g>`, `oballPanelSumEqP55G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP55`, `oballPanelPairSumP55` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 55` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 55` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP55N<i>G<g>`,
`oballOutputP55N<i>` of the node modules `P55Q0.lean` to `P55Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `55`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP55 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP55N0, oballOutP55N1, oballOutP55N2, oballOutP55N3, oballOutP55N4,
    oballOutP55N5, oballOutP55N6, oballOutP55N7, oballOutP55N8, oballOutP55N9,
    oballOutP55N10, oballOutP55N11, oballOutP55N12, oballOutP55N13, oballOutP55N14,
    oballOutP55N15, oballOutP55N16, oballOutP55N17, oballOutP55N18, oballOutP55N19,
    oballOutP55N20, oballOutP55N21, oballOutP55N22, oballOutP55N23, oballOutP55N24,
    oballOutP55N25, oballOutP55N26, oballOutP55N27, oballOutP55N28, oballOutP55N29,
    oballOutP55N30, oballOutP55N31] i 0

/-- **Every node of panel `55` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP55 : ∀ i < 32, NodeChecks 55 i (oballPanelOutP55 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 55) rfl oballGroupP55N0G0 oballGroupP55N0G1 oballGroupP55N0G2
      oballGroupP55N0G3 oballGroupP55N0G4 oballOutputP55N0,
    nodeChecks_of_five (s := nodeShift 55) rfl oballGroupP55N1G0 oballGroupP55N1G1 oballGroupP55N1G2
      oballGroupP55N1G3 oballGroupP55N1G4 oballOutputP55N1,
    nodeChecks_of_five (s := nodeShift 55) rfl oballGroupP55N2G0 oballGroupP55N2G1 oballGroupP55N2G2
      oballGroupP55N2G3 oballGroupP55N2G4 oballOutputP55N2,
    nodeChecks_of_five (s := nodeShift 55) rfl oballGroupP55N3G0 oballGroupP55N3G1 oballGroupP55N3G2
      oballGroupP55N3G3 oballGroupP55N3G4 oballOutputP55N3,
    nodeChecks_of_five (s := nodeShift 55) rfl oballGroupP55N4G0 oballGroupP55N4G1 oballGroupP55N4G2
      oballGroupP55N4G3 oballGroupP55N4G4 oballOutputP55N4,
    nodeChecks_of_five (s := nodeShift 55) rfl oballGroupP55N5G0 oballGroupP55N5G1 oballGroupP55N5G2
      oballGroupP55N5G3 oballGroupP55N5G4 oballOutputP55N5,
    nodeChecks_of_five (s := nodeShift 55) rfl oballGroupP55N6G0 oballGroupP55N6G1 oballGroupP55N6G2
      oballGroupP55N6G3 oballGroupP55N6G4 oballOutputP55N6,
    nodeChecks_of_five (s := nodeShift 55) rfl oballGroupP55N7G0 oballGroupP55N7G1 oballGroupP55N7G2
      oballGroupP55N7G3 oballGroupP55N7G4 oballOutputP55N7,
    nodeChecks_of_five (s := nodeShift 55) rfl oballGroupP55N8G0 oballGroupP55N8G1 oballGroupP55N8G2
      oballGroupP55N8G3 oballGroupP55N8G4 oballOutputP55N8,
    nodeChecks_of_five (s := nodeShift 55) rfl oballGroupP55N9G0 oballGroupP55N9G1 oballGroupP55N9G2
      oballGroupP55N9G3 oballGroupP55N9G4 oballOutputP55N9,
    nodeChecks_of_five (s := nodeShift 55) rfl oballGroupP55N10G0 oballGroupP55N10G1
      oballGroupP55N10G2 oballGroupP55N10G3 oballGroupP55N10G4 oballOutputP55N10,
    nodeChecks_of_five (s := nodeShift 55) rfl oballGroupP55N11G0 oballGroupP55N11G1
      oballGroupP55N11G2 oballGroupP55N11G3 oballGroupP55N11G4 oballOutputP55N11,
    nodeChecks_of_five (s := nodeShift 55) rfl oballGroupP55N12G0 oballGroupP55N12G1
      oballGroupP55N12G2 oballGroupP55N12G3 oballGroupP55N12G4 oballOutputP55N12,
    nodeChecks_of_five (s := nodeShift 55) rfl oballGroupP55N13G0 oballGroupP55N13G1
      oballGroupP55N13G2 oballGroupP55N13G3 oballGroupP55N13G4 oballOutputP55N13,
    nodeChecks_of_five (s := nodeShift 55) rfl oballGroupP55N14G0 oballGroupP55N14G1
      oballGroupP55N14G2 oballGroupP55N14G3 oballGroupP55N14G4 oballOutputP55N14,
    nodeChecks_of_five (s := nodeShift 55) rfl oballGroupP55N15G0 oballGroupP55N15G1
      oballGroupP55N15G2 oballGroupP55N15G3 oballGroupP55N15G4 oballOutputP55N15,
    nodeChecks_of_five (s := nodeShift 55) rfl oballGroupP55N16G0 oballGroupP55N16G1
      oballGroupP55N16G2 oballGroupP55N16G3 oballGroupP55N16G4 oballOutputP55N16,
    nodeChecks_of_five (s := nodeShift 55) rfl oballGroupP55N17G0 oballGroupP55N17G1
      oballGroupP55N17G2 oballGroupP55N17G3 oballGroupP55N17G4 oballOutputP55N17,
    nodeChecks_of_five (s := nodeShift 55) rfl oballGroupP55N18G0 oballGroupP55N18G1
      oballGroupP55N18G2 oballGroupP55N18G3 oballGroupP55N18G4 oballOutputP55N18,
    nodeChecks_of_five (s := nodeShift 55) rfl oballGroupP55N19G0 oballGroupP55N19G1
      oballGroupP55N19G2 oballGroupP55N19G3 oballGroupP55N19G4 oballOutputP55N19,
    nodeChecks_of_five (s := nodeShift 55) rfl oballGroupP55N20G0 oballGroupP55N20G1
      oballGroupP55N20G2 oballGroupP55N20G3 oballGroupP55N20G4 oballOutputP55N20,
    nodeChecks_of_five (s := nodeShift 55) rfl oballGroupP55N21G0 oballGroupP55N21G1
      oballGroupP55N21G2 oballGroupP55N21G3 oballGroupP55N21G4 oballOutputP55N21,
    nodeChecks_of_five (s := nodeShift 55) rfl oballGroupP55N22G0 oballGroupP55N22G1
      oballGroupP55N22G2 oballGroupP55N22G3 oballGroupP55N22G4 oballOutputP55N22,
    nodeChecks_of_five (s := nodeShift 55) rfl oballGroupP55N23G0 oballGroupP55N23G1
      oballGroupP55N23G2 oballGroupP55N23G3 oballGroupP55N23G4 oballOutputP55N23,
    nodeChecks_of_five (s := nodeShift 55) rfl oballGroupP55N24G0 oballGroupP55N24G1
      oballGroupP55N24G2 oballGroupP55N24G3 oballGroupP55N24G4 oballOutputP55N24,
    nodeChecks_of_five (s := nodeShift 55) rfl oballGroupP55N25G0 oballGroupP55N25G1
      oballGroupP55N25G2 oballGroupP55N25G3 oballGroupP55N25G4 oballOutputP55N25,
    nodeChecks_of_five (s := nodeShift 55) rfl oballGroupP55N26G0 oballGroupP55N26G1
      oballGroupP55N26G2 oballGroupP55N26G3 oballGroupP55N26G4 oballOutputP55N26,
    nodeChecks_of_five (s := nodeShift 55) rfl oballGroupP55N27G0 oballGroupP55N27G1
      oballGroupP55N27G2 oballGroupP55N27G3 oballGroupP55N27G4 oballOutputP55N27,
    nodeChecks_of_five (s := nodeShift 55) rfl oballGroupP55N28G0 oballGroupP55N28G1
      oballGroupP55N28G2 oballGroupP55N28G3 oballGroupP55N28G4 oballOutputP55N28,
    nodeChecks_of_five (s := nodeShift 55) rfl oballGroupP55N29G0 oballGroupP55N29G1
      oballGroupP55N29G2 oballGroupP55N29G3 oballGroupP55N29G4 oballOutputP55N29,
    nodeChecks_of_five (s := nodeShift 55) rfl oballGroupP55N30G0 oballGroupP55N30G1
      oballGroupP55N30G2 oballGroupP55N30G3 oballGroupP55N30G4 oballOutputP55N30,
    nodeChecks_of_five (s := nodeShift 55) rfl oballGroupP55N31G0 oballGroupP55N31G1
      oballGroupP55N31G2 oballGroupP55N31G3 oballGroupP55N31G4 oballOutputP55N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `55`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP55G0 : ℕ := kernel_nat% (panelSumNat 55 0 oballPanelOutP55)

/-- The literal of the block `0` of panel `55` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP55G0 :
    (oballPanelSumP55G0 : ℤ) = panelSumInt 55 0 oballPanelOutP55 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `55`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP55G1 : ℕ := kernel_nat% (panelSumNat 55 1 oballPanelOutP55)

/-- The literal of the block `1` of panel `55` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP55G1 :
    (oballPanelSumP55G1 : ℤ) = panelSumInt 55 1 oballPanelOutP55 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `55`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP55G2 : ℕ := kernel_nat% (panelSumNat 55 2 oballPanelOutP55)

/-- The literal of the block `2` of panel `55` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP55G2 :
    (oballPanelSumP55G2 : ℤ) = panelSumInt 55 2 oballPanelOutP55 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `55`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP55G3 : ℕ := kernel_nat% (panelSumNat 55 3 oballPanelOutP55)

/-- The literal of the block `3` of panel `55` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP55G3 :
    (oballPanelSumP55G3 : ℤ) = panelSumInt 55 3 oballPanelOutP55 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `55`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP55G4 : ℕ := kernel_nat% (panelSumNat 55 4 oballPanelOutP55)

/-- The literal of the block `4` of panel `55` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP55G4 :
    (oballPanelSumP55G4 : ℤ) = panelSumInt 55 4 oballPanelOutP55 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `55`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP55 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP55G0, oballPanelSumP55G1, oballPanelSumP55G2, oballPanelSumP55G3,
    oballPanelSumP55G4] g 0

/-- **The sums of the rule on panel `55`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 55` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP55 : ∀ g < 5, (oballPanelSumsP55 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 55 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 55 g fun i hi ↦ (oballPanelChecksP55 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP55G0, oballPanelSumEqP55G1, oballPanelSumEqP55G2,
    oballPanelSumEqP55G3, oballPanelSumEqP55G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
