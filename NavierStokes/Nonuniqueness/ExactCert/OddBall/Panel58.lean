/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P58Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P58Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P58Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P58Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P58Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P58Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P58Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P58Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `58`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `58` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP58` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP58` (one example): `NodeChecks 58 i (oballPanelOutP58 i)` for `i < 32`.
* `oballPanelSumP58G<g>`, `oballPanelSumEqP58G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP58`, `oballPanelPairSumP58` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 58` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 58` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP58N<i>G<g>`,
`oballOutputP58N<i>` of the node modules `P58Q0.lean` to `P58Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `58`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP58 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP58N0, oballOutP58N1, oballOutP58N2, oballOutP58N3, oballOutP58N4,
    oballOutP58N5, oballOutP58N6, oballOutP58N7, oballOutP58N8, oballOutP58N9,
    oballOutP58N10, oballOutP58N11, oballOutP58N12, oballOutP58N13, oballOutP58N14,
    oballOutP58N15, oballOutP58N16, oballOutP58N17, oballOutP58N18, oballOutP58N19,
    oballOutP58N20, oballOutP58N21, oballOutP58N22, oballOutP58N23, oballOutP58N24,
    oballOutP58N25, oballOutP58N26, oballOutP58N27, oballOutP58N28, oballOutP58N29,
    oballOutP58N30, oballOutP58N31] i 0

/-- **Every node of panel `58` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP58 : ∀ i < 32, NodeChecks 58 i (oballPanelOutP58 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 58) rfl oballGroupP58N0G0 oballGroupP58N0G1 oballGroupP58N0G2
      oballGroupP58N0G3 oballGroupP58N0G4 oballOutputP58N0,
    nodeChecks_of_five (s := nodeShift 58) rfl oballGroupP58N1G0 oballGroupP58N1G1 oballGroupP58N1G2
      oballGroupP58N1G3 oballGroupP58N1G4 oballOutputP58N1,
    nodeChecks_of_five (s := nodeShift 58) rfl oballGroupP58N2G0 oballGroupP58N2G1 oballGroupP58N2G2
      oballGroupP58N2G3 oballGroupP58N2G4 oballOutputP58N2,
    nodeChecks_of_five (s := nodeShift 58) rfl oballGroupP58N3G0 oballGroupP58N3G1 oballGroupP58N3G2
      oballGroupP58N3G3 oballGroupP58N3G4 oballOutputP58N3,
    nodeChecks_of_five (s := nodeShift 58) rfl oballGroupP58N4G0 oballGroupP58N4G1 oballGroupP58N4G2
      oballGroupP58N4G3 oballGroupP58N4G4 oballOutputP58N4,
    nodeChecks_of_five (s := nodeShift 58) rfl oballGroupP58N5G0 oballGroupP58N5G1 oballGroupP58N5G2
      oballGroupP58N5G3 oballGroupP58N5G4 oballOutputP58N5,
    nodeChecks_of_five (s := nodeShift 58) rfl oballGroupP58N6G0 oballGroupP58N6G1 oballGroupP58N6G2
      oballGroupP58N6G3 oballGroupP58N6G4 oballOutputP58N6,
    nodeChecks_of_five (s := nodeShift 58) rfl oballGroupP58N7G0 oballGroupP58N7G1 oballGroupP58N7G2
      oballGroupP58N7G3 oballGroupP58N7G4 oballOutputP58N7,
    nodeChecks_of_five (s := nodeShift 58) rfl oballGroupP58N8G0 oballGroupP58N8G1 oballGroupP58N8G2
      oballGroupP58N8G3 oballGroupP58N8G4 oballOutputP58N8,
    nodeChecks_of_five (s := nodeShift 58) rfl oballGroupP58N9G0 oballGroupP58N9G1 oballGroupP58N9G2
      oballGroupP58N9G3 oballGroupP58N9G4 oballOutputP58N9,
    nodeChecks_of_five (s := nodeShift 58) rfl oballGroupP58N10G0 oballGroupP58N10G1
      oballGroupP58N10G2 oballGroupP58N10G3 oballGroupP58N10G4 oballOutputP58N10,
    nodeChecks_of_five (s := nodeShift 58) rfl oballGroupP58N11G0 oballGroupP58N11G1
      oballGroupP58N11G2 oballGroupP58N11G3 oballGroupP58N11G4 oballOutputP58N11,
    nodeChecks_of_five (s := nodeShift 58) rfl oballGroupP58N12G0 oballGroupP58N12G1
      oballGroupP58N12G2 oballGroupP58N12G3 oballGroupP58N12G4 oballOutputP58N12,
    nodeChecks_of_five (s := nodeShift 58) rfl oballGroupP58N13G0 oballGroupP58N13G1
      oballGroupP58N13G2 oballGroupP58N13G3 oballGroupP58N13G4 oballOutputP58N13,
    nodeChecks_of_five (s := nodeShift 58) rfl oballGroupP58N14G0 oballGroupP58N14G1
      oballGroupP58N14G2 oballGroupP58N14G3 oballGroupP58N14G4 oballOutputP58N14,
    nodeChecks_of_five (s := nodeShift 58) rfl oballGroupP58N15G0 oballGroupP58N15G1
      oballGroupP58N15G2 oballGroupP58N15G3 oballGroupP58N15G4 oballOutputP58N15,
    nodeChecks_of_five (s := nodeShift 58) rfl oballGroupP58N16G0 oballGroupP58N16G1
      oballGroupP58N16G2 oballGroupP58N16G3 oballGroupP58N16G4 oballOutputP58N16,
    nodeChecks_of_five (s := nodeShift 58) rfl oballGroupP58N17G0 oballGroupP58N17G1
      oballGroupP58N17G2 oballGroupP58N17G3 oballGroupP58N17G4 oballOutputP58N17,
    nodeChecks_of_five (s := nodeShift 58) rfl oballGroupP58N18G0 oballGroupP58N18G1
      oballGroupP58N18G2 oballGroupP58N18G3 oballGroupP58N18G4 oballOutputP58N18,
    nodeChecks_of_five (s := nodeShift 58) rfl oballGroupP58N19G0 oballGroupP58N19G1
      oballGroupP58N19G2 oballGroupP58N19G3 oballGroupP58N19G4 oballOutputP58N19,
    nodeChecks_of_five (s := nodeShift 58) rfl oballGroupP58N20G0 oballGroupP58N20G1
      oballGroupP58N20G2 oballGroupP58N20G3 oballGroupP58N20G4 oballOutputP58N20,
    nodeChecks_of_five (s := nodeShift 58) rfl oballGroupP58N21G0 oballGroupP58N21G1
      oballGroupP58N21G2 oballGroupP58N21G3 oballGroupP58N21G4 oballOutputP58N21,
    nodeChecks_of_five (s := nodeShift 58) rfl oballGroupP58N22G0 oballGroupP58N22G1
      oballGroupP58N22G2 oballGroupP58N22G3 oballGroupP58N22G4 oballOutputP58N22,
    nodeChecks_of_five (s := nodeShift 58) rfl oballGroupP58N23G0 oballGroupP58N23G1
      oballGroupP58N23G2 oballGroupP58N23G3 oballGroupP58N23G4 oballOutputP58N23,
    nodeChecks_of_five (s := nodeShift 58) rfl oballGroupP58N24G0 oballGroupP58N24G1
      oballGroupP58N24G2 oballGroupP58N24G3 oballGroupP58N24G4 oballOutputP58N24,
    nodeChecks_of_five (s := nodeShift 58) rfl oballGroupP58N25G0 oballGroupP58N25G1
      oballGroupP58N25G2 oballGroupP58N25G3 oballGroupP58N25G4 oballOutputP58N25,
    nodeChecks_of_five (s := nodeShift 58) rfl oballGroupP58N26G0 oballGroupP58N26G1
      oballGroupP58N26G2 oballGroupP58N26G3 oballGroupP58N26G4 oballOutputP58N26,
    nodeChecks_of_five (s := nodeShift 58) rfl oballGroupP58N27G0 oballGroupP58N27G1
      oballGroupP58N27G2 oballGroupP58N27G3 oballGroupP58N27G4 oballOutputP58N27,
    nodeChecks_of_five (s := nodeShift 58) rfl oballGroupP58N28G0 oballGroupP58N28G1
      oballGroupP58N28G2 oballGroupP58N28G3 oballGroupP58N28G4 oballOutputP58N28,
    nodeChecks_of_five (s := nodeShift 58) rfl oballGroupP58N29G0 oballGroupP58N29G1
      oballGroupP58N29G2 oballGroupP58N29G3 oballGroupP58N29G4 oballOutputP58N29,
    nodeChecks_of_five (s := nodeShift 58) rfl oballGroupP58N30G0 oballGroupP58N30G1
      oballGroupP58N30G2 oballGroupP58N30G3 oballGroupP58N30G4 oballOutputP58N30,
    nodeChecks_of_five (s := nodeShift 58) rfl oballGroupP58N31G0 oballGroupP58N31G1
      oballGroupP58N31G2 oballGroupP58N31G3 oballGroupP58N31G4 oballOutputP58N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `58`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP58G0 : ℕ := kernel_nat% (panelSumNat 58 0 oballPanelOutP58)

/-- The literal of the block `0` of panel `58` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP58G0 :
    (oballPanelSumP58G0 : ℤ) = panelSumInt 58 0 oballPanelOutP58 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `58`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP58G1 : ℕ := kernel_nat% (panelSumNat 58 1 oballPanelOutP58)

/-- The literal of the block `1` of panel `58` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP58G1 :
    (oballPanelSumP58G1 : ℤ) = panelSumInt 58 1 oballPanelOutP58 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `58`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP58G2 : ℕ := kernel_nat% (panelSumNat 58 2 oballPanelOutP58)

/-- The literal of the block `2` of panel `58` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP58G2 :
    (oballPanelSumP58G2 : ℤ) = panelSumInt 58 2 oballPanelOutP58 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `58`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP58G3 : ℕ := kernel_nat% (panelSumNat 58 3 oballPanelOutP58)

/-- The literal of the block `3` of panel `58` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP58G3 :
    (oballPanelSumP58G3 : ℤ) = panelSumInt 58 3 oballPanelOutP58 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `58`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP58G4 : ℕ := kernel_nat% (panelSumNat 58 4 oballPanelOutP58)

/-- The literal of the block `4` of panel `58` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP58G4 :
    (oballPanelSumP58G4 : ℤ) = panelSumInt 58 4 oballPanelOutP58 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `58`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP58 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP58G0, oballPanelSumP58G1, oballPanelSumP58G2, oballPanelSumP58G3,
    oballPanelSumP58G4] g 0

/-- **The sums of the rule on panel `58`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 58` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP58 : ∀ g < 5, (oballPanelSumsP58 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 58 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 58 g fun i hi ↦ (oballPanelChecksP58 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP58G0, oballPanelSumEqP58G1, oballPanelSumEqP58G2,
    oballPanelSumEqP58G3, oballPanelSumEqP58G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
