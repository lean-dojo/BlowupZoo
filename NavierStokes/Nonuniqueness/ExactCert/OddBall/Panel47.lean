/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P47Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P47Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P47Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P47Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P47Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P47Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P47Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P47Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `47`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `47` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP47` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP47` (one example): `NodeChecks 47 i (oballPanelOutP47 i)` for `i < 32`.
* `oballPanelSumP47G<g>`, `oballPanelSumEqP47G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP47`, `oballPanelPairSumP47` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 47` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 47` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP47N<i>G<g>`,
`oballOutputP47N<i>` of the node modules `P47Q0.lean` to `P47Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `47`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP47 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP47N0, oballOutP47N1, oballOutP47N2, oballOutP47N3, oballOutP47N4,
    oballOutP47N5, oballOutP47N6, oballOutP47N7, oballOutP47N8, oballOutP47N9,
    oballOutP47N10, oballOutP47N11, oballOutP47N12, oballOutP47N13, oballOutP47N14,
    oballOutP47N15, oballOutP47N16, oballOutP47N17, oballOutP47N18, oballOutP47N19,
    oballOutP47N20, oballOutP47N21, oballOutP47N22, oballOutP47N23, oballOutP47N24,
    oballOutP47N25, oballOutP47N26, oballOutP47N27, oballOutP47N28, oballOutP47N29,
    oballOutP47N30, oballOutP47N31] i 0

/-- **Every node of panel `47` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP47 : ∀ i < 32, NodeChecks 47 i (oballPanelOutP47 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 47) rfl oballGroupP47N0G0 oballGroupP47N0G1 oballGroupP47N0G2
      oballGroupP47N0G3 oballGroupP47N0G4 oballOutputP47N0,
    nodeChecks_of_five (s := nodeShift 47) rfl oballGroupP47N1G0 oballGroupP47N1G1 oballGroupP47N1G2
      oballGroupP47N1G3 oballGroupP47N1G4 oballOutputP47N1,
    nodeChecks_of_five (s := nodeShift 47) rfl oballGroupP47N2G0 oballGroupP47N2G1 oballGroupP47N2G2
      oballGroupP47N2G3 oballGroupP47N2G4 oballOutputP47N2,
    nodeChecks_of_five (s := nodeShift 47) rfl oballGroupP47N3G0 oballGroupP47N3G1 oballGroupP47N3G2
      oballGroupP47N3G3 oballGroupP47N3G4 oballOutputP47N3,
    nodeChecks_of_five (s := nodeShift 47) rfl oballGroupP47N4G0 oballGroupP47N4G1 oballGroupP47N4G2
      oballGroupP47N4G3 oballGroupP47N4G4 oballOutputP47N4,
    nodeChecks_of_five (s := nodeShift 47) rfl oballGroupP47N5G0 oballGroupP47N5G1 oballGroupP47N5G2
      oballGroupP47N5G3 oballGroupP47N5G4 oballOutputP47N5,
    nodeChecks_of_five (s := nodeShift 47) rfl oballGroupP47N6G0 oballGroupP47N6G1 oballGroupP47N6G2
      oballGroupP47N6G3 oballGroupP47N6G4 oballOutputP47N6,
    nodeChecks_of_five (s := nodeShift 47) rfl oballGroupP47N7G0 oballGroupP47N7G1 oballGroupP47N7G2
      oballGroupP47N7G3 oballGroupP47N7G4 oballOutputP47N7,
    nodeChecks_of_five (s := nodeShift 47) rfl oballGroupP47N8G0 oballGroupP47N8G1 oballGroupP47N8G2
      oballGroupP47N8G3 oballGroupP47N8G4 oballOutputP47N8,
    nodeChecks_of_five (s := nodeShift 47) rfl oballGroupP47N9G0 oballGroupP47N9G1 oballGroupP47N9G2
      oballGroupP47N9G3 oballGroupP47N9G4 oballOutputP47N9,
    nodeChecks_of_five (s := nodeShift 47) rfl oballGroupP47N10G0 oballGroupP47N10G1
      oballGroupP47N10G2 oballGroupP47N10G3 oballGroupP47N10G4 oballOutputP47N10,
    nodeChecks_of_five (s := nodeShift 47) rfl oballGroupP47N11G0 oballGroupP47N11G1
      oballGroupP47N11G2 oballGroupP47N11G3 oballGroupP47N11G4 oballOutputP47N11,
    nodeChecks_of_five (s := nodeShift 47) rfl oballGroupP47N12G0 oballGroupP47N12G1
      oballGroupP47N12G2 oballGroupP47N12G3 oballGroupP47N12G4 oballOutputP47N12,
    nodeChecks_of_five (s := nodeShift 47) rfl oballGroupP47N13G0 oballGroupP47N13G1
      oballGroupP47N13G2 oballGroupP47N13G3 oballGroupP47N13G4 oballOutputP47N13,
    nodeChecks_of_five (s := nodeShift 47) rfl oballGroupP47N14G0 oballGroupP47N14G1
      oballGroupP47N14G2 oballGroupP47N14G3 oballGroupP47N14G4 oballOutputP47N14,
    nodeChecks_of_five (s := nodeShift 47) rfl oballGroupP47N15G0 oballGroupP47N15G1
      oballGroupP47N15G2 oballGroupP47N15G3 oballGroupP47N15G4 oballOutputP47N15,
    nodeChecks_of_five (s := nodeShift 47) rfl oballGroupP47N16G0 oballGroupP47N16G1
      oballGroupP47N16G2 oballGroupP47N16G3 oballGroupP47N16G4 oballOutputP47N16,
    nodeChecks_of_five (s := nodeShift 47) rfl oballGroupP47N17G0 oballGroupP47N17G1
      oballGroupP47N17G2 oballGroupP47N17G3 oballGroupP47N17G4 oballOutputP47N17,
    nodeChecks_of_five (s := nodeShift 47) rfl oballGroupP47N18G0 oballGroupP47N18G1
      oballGroupP47N18G2 oballGroupP47N18G3 oballGroupP47N18G4 oballOutputP47N18,
    nodeChecks_of_five (s := nodeShift 47) rfl oballGroupP47N19G0 oballGroupP47N19G1
      oballGroupP47N19G2 oballGroupP47N19G3 oballGroupP47N19G4 oballOutputP47N19,
    nodeChecks_of_five (s := nodeShift 47) rfl oballGroupP47N20G0 oballGroupP47N20G1
      oballGroupP47N20G2 oballGroupP47N20G3 oballGroupP47N20G4 oballOutputP47N20,
    nodeChecks_of_five (s := nodeShift 47) rfl oballGroupP47N21G0 oballGroupP47N21G1
      oballGroupP47N21G2 oballGroupP47N21G3 oballGroupP47N21G4 oballOutputP47N21,
    nodeChecks_of_five (s := nodeShift 47) rfl oballGroupP47N22G0 oballGroupP47N22G1
      oballGroupP47N22G2 oballGroupP47N22G3 oballGroupP47N22G4 oballOutputP47N22,
    nodeChecks_of_five (s := nodeShift 47) rfl oballGroupP47N23G0 oballGroupP47N23G1
      oballGroupP47N23G2 oballGroupP47N23G3 oballGroupP47N23G4 oballOutputP47N23,
    nodeChecks_of_five (s := nodeShift 47) rfl oballGroupP47N24G0 oballGroupP47N24G1
      oballGroupP47N24G2 oballGroupP47N24G3 oballGroupP47N24G4 oballOutputP47N24,
    nodeChecks_of_five (s := nodeShift 47) rfl oballGroupP47N25G0 oballGroupP47N25G1
      oballGroupP47N25G2 oballGroupP47N25G3 oballGroupP47N25G4 oballOutputP47N25,
    nodeChecks_of_five (s := nodeShift 47) rfl oballGroupP47N26G0 oballGroupP47N26G1
      oballGroupP47N26G2 oballGroupP47N26G3 oballGroupP47N26G4 oballOutputP47N26,
    nodeChecks_of_five (s := nodeShift 47) rfl oballGroupP47N27G0 oballGroupP47N27G1
      oballGroupP47N27G2 oballGroupP47N27G3 oballGroupP47N27G4 oballOutputP47N27,
    nodeChecks_of_five (s := nodeShift 47) rfl oballGroupP47N28G0 oballGroupP47N28G1
      oballGroupP47N28G2 oballGroupP47N28G3 oballGroupP47N28G4 oballOutputP47N28,
    nodeChecks_of_five (s := nodeShift 47) rfl oballGroupP47N29G0 oballGroupP47N29G1
      oballGroupP47N29G2 oballGroupP47N29G3 oballGroupP47N29G4 oballOutputP47N29,
    nodeChecks_of_five (s := nodeShift 47) rfl oballGroupP47N30G0 oballGroupP47N30G1
      oballGroupP47N30G2 oballGroupP47N30G3 oballGroupP47N30G4 oballOutputP47N30,
    nodeChecks_of_five (s := nodeShift 47) rfl oballGroupP47N31G0 oballGroupP47N31G1
      oballGroupP47N31G2 oballGroupP47N31G3 oballGroupP47N31G4 oballOutputP47N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `47`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP47G0 : ℕ := kernel_nat% (panelSumNat 47 0 oballPanelOutP47)

/-- The literal of the block `0` of panel `47` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP47G0 :
    (oballPanelSumP47G0 : ℤ) = panelSumInt 47 0 oballPanelOutP47 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `47`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP47G1 : ℕ := kernel_nat% (panelSumNat 47 1 oballPanelOutP47)

/-- The literal of the block `1` of panel `47` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP47G1 :
    (oballPanelSumP47G1 : ℤ) = panelSumInt 47 1 oballPanelOutP47 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `47`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP47G2 : ℕ := kernel_nat% (panelSumNat 47 2 oballPanelOutP47)

/-- The literal of the block `2` of panel `47` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP47G2 :
    (oballPanelSumP47G2 : ℤ) = panelSumInt 47 2 oballPanelOutP47 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `47`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP47G3 : ℕ := kernel_nat% (panelSumNat 47 3 oballPanelOutP47)

/-- The literal of the block `3` of panel `47` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP47G3 :
    (oballPanelSumP47G3 : ℤ) = panelSumInt 47 3 oballPanelOutP47 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `47`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP47G4 : ℕ := kernel_nat% (panelSumNat 47 4 oballPanelOutP47)

/-- The literal of the block `4` of panel `47` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP47G4 :
    (oballPanelSumP47G4 : ℤ) = panelSumInt 47 4 oballPanelOutP47 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `47`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP47 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP47G0, oballPanelSumP47G1, oballPanelSumP47G2, oballPanelSumP47G3,
    oballPanelSumP47G4] g 0

/-- **The sums of the rule on panel `47`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 47` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP47 : ∀ g < 5, (oballPanelSumsP47 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 47 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 47 g fun i hi ↦ (oballPanelChecksP47 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP47G0, oballPanelSumEqP47G1, oballPanelSumEqP47G2,
    oballPanelSumEqP47G3, oballPanelSumEqP47G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
