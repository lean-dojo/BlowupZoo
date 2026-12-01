/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P17Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P17Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P17Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P17Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P17Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P17Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P17Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P17Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `17`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `17` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP17` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP17` (one example): `NodeChecks 17 i (oballPanelOutP17 i)` for `i < 32`.
* `oballPanelSumP17G<g>`, `oballPanelSumEqP17G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP17`, `oballPanelPairSumP17` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 17` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 17` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP17N<i>G<g>`,
`oballOutputP17N<i>` of the node modules `P17Q0.lean` to `P17Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `17`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP17 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP17N0, oballOutP17N1, oballOutP17N2, oballOutP17N3, oballOutP17N4,
    oballOutP17N5, oballOutP17N6, oballOutP17N7, oballOutP17N8, oballOutP17N9,
    oballOutP17N10, oballOutP17N11, oballOutP17N12, oballOutP17N13, oballOutP17N14,
    oballOutP17N15, oballOutP17N16, oballOutP17N17, oballOutP17N18, oballOutP17N19,
    oballOutP17N20, oballOutP17N21, oballOutP17N22, oballOutP17N23, oballOutP17N24,
    oballOutP17N25, oballOutP17N26, oballOutP17N27, oballOutP17N28, oballOutP17N29,
    oballOutP17N30, oballOutP17N31] i 0

/-- **Every node of panel `17` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP17 : ∀ i < 32, NodeChecks 17 i (oballPanelOutP17 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 17) rfl oballGroupP17N0G0 oballGroupP17N0G1 oballGroupP17N0G2
      oballGroupP17N0G3 oballGroupP17N0G4 oballOutputP17N0,
    nodeChecks_of_five (s := nodeShift 17) rfl oballGroupP17N1G0 oballGroupP17N1G1 oballGroupP17N1G2
      oballGroupP17N1G3 oballGroupP17N1G4 oballOutputP17N1,
    nodeChecks_of_five (s := nodeShift 17) rfl oballGroupP17N2G0 oballGroupP17N2G1 oballGroupP17N2G2
      oballGroupP17N2G3 oballGroupP17N2G4 oballOutputP17N2,
    nodeChecks_of_five (s := nodeShift 17) rfl oballGroupP17N3G0 oballGroupP17N3G1 oballGroupP17N3G2
      oballGroupP17N3G3 oballGroupP17N3G4 oballOutputP17N3,
    nodeChecks_of_five (s := nodeShift 17) rfl oballGroupP17N4G0 oballGroupP17N4G1 oballGroupP17N4G2
      oballGroupP17N4G3 oballGroupP17N4G4 oballOutputP17N4,
    nodeChecks_of_five (s := nodeShift 17) rfl oballGroupP17N5G0 oballGroupP17N5G1 oballGroupP17N5G2
      oballGroupP17N5G3 oballGroupP17N5G4 oballOutputP17N5,
    nodeChecks_of_five (s := nodeShift 17) rfl oballGroupP17N6G0 oballGroupP17N6G1 oballGroupP17N6G2
      oballGroupP17N6G3 oballGroupP17N6G4 oballOutputP17N6,
    nodeChecks_of_five (s := nodeShift 17) rfl oballGroupP17N7G0 oballGroupP17N7G1 oballGroupP17N7G2
      oballGroupP17N7G3 oballGroupP17N7G4 oballOutputP17N7,
    nodeChecks_of_five (s := nodeShift 17) rfl oballGroupP17N8G0 oballGroupP17N8G1 oballGroupP17N8G2
      oballGroupP17N8G3 oballGroupP17N8G4 oballOutputP17N8,
    nodeChecks_of_five (s := nodeShift 17) rfl oballGroupP17N9G0 oballGroupP17N9G1 oballGroupP17N9G2
      oballGroupP17N9G3 oballGroupP17N9G4 oballOutputP17N9,
    nodeChecks_of_five (s := nodeShift 17) rfl oballGroupP17N10G0 oballGroupP17N10G1
      oballGroupP17N10G2 oballGroupP17N10G3 oballGroupP17N10G4 oballOutputP17N10,
    nodeChecks_of_five (s := nodeShift 17) rfl oballGroupP17N11G0 oballGroupP17N11G1
      oballGroupP17N11G2 oballGroupP17N11G3 oballGroupP17N11G4 oballOutputP17N11,
    nodeChecks_of_five (s := nodeShift 17) rfl oballGroupP17N12G0 oballGroupP17N12G1
      oballGroupP17N12G2 oballGroupP17N12G3 oballGroupP17N12G4 oballOutputP17N12,
    nodeChecks_of_five (s := nodeShift 17) rfl oballGroupP17N13G0 oballGroupP17N13G1
      oballGroupP17N13G2 oballGroupP17N13G3 oballGroupP17N13G4 oballOutputP17N13,
    nodeChecks_of_five (s := nodeShift 17) rfl oballGroupP17N14G0 oballGroupP17N14G1
      oballGroupP17N14G2 oballGroupP17N14G3 oballGroupP17N14G4 oballOutputP17N14,
    nodeChecks_of_five (s := nodeShift 17) rfl oballGroupP17N15G0 oballGroupP17N15G1
      oballGroupP17N15G2 oballGroupP17N15G3 oballGroupP17N15G4 oballOutputP17N15,
    nodeChecks_of_five (s := nodeShift 17) rfl oballGroupP17N16G0 oballGroupP17N16G1
      oballGroupP17N16G2 oballGroupP17N16G3 oballGroupP17N16G4 oballOutputP17N16,
    nodeChecks_of_five (s := nodeShift 17) rfl oballGroupP17N17G0 oballGroupP17N17G1
      oballGroupP17N17G2 oballGroupP17N17G3 oballGroupP17N17G4 oballOutputP17N17,
    nodeChecks_of_five (s := nodeShift 17) rfl oballGroupP17N18G0 oballGroupP17N18G1
      oballGroupP17N18G2 oballGroupP17N18G3 oballGroupP17N18G4 oballOutputP17N18,
    nodeChecks_of_five (s := nodeShift 17) rfl oballGroupP17N19G0 oballGroupP17N19G1
      oballGroupP17N19G2 oballGroupP17N19G3 oballGroupP17N19G4 oballOutputP17N19,
    nodeChecks_of_five (s := nodeShift 17) rfl oballGroupP17N20G0 oballGroupP17N20G1
      oballGroupP17N20G2 oballGroupP17N20G3 oballGroupP17N20G4 oballOutputP17N20,
    nodeChecks_of_five (s := nodeShift 17) rfl oballGroupP17N21G0 oballGroupP17N21G1
      oballGroupP17N21G2 oballGroupP17N21G3 oballGroupP17N21G4 oballOutputP17N21,
    nodeChecks_of_five (s := nodeShift 17) rfl oballGroupP17N22G0 oballGroupP17N22G1
      oballGroupP17N22G2 oballGroupP17N22G3 oballGroupP17N22G4 oballOutputP17N22,
    nodeChecks_of_five (s := nodeShift 17) rfl oballGroupP17N23G0 oballGroupP17N23G1
      oballGroupP17N23G2 oballGroupP17N23G3 oballGroupP17N23G4 oballOutputP17N23,
    nodeChecks_of_five (s := nodeShift 17) rfl oballGroupP17N24G0 oballGroupP17N24G1
      oballGroupP17N24G2 oballGroupP17N24G3 oballGroupP17N24G4 oballOutputP17N24,
    nodeChecks_of_five (s := nodeShift 17) rfl oballGroupP17N25G0 oballGroupP17N25G1
      oballGroupP17N25G2 oballGroupP17N25G3 oballGroupP17N25G4 oballOutputP17N25,
    nodeChecks_of_five (s := nodeShift 17) rfl oballGroupP17N26G0 oballGroupP17N26G1
      oballGroupP17N26G2 oballGroupP17N26G3 oballGroupP17N26G4 oballOutputP17N26,
    nodeChecks_of_five (s := nodeShift 17) rfl oballGroupP17N27G0 oballGroupP17N27G1
      oballGroupP17N27G2 oballGroupP17N27G3 oballGroupP17N27G4 oballOutputP17N27,
    nodeChecks_of_five (s := nodeShift 17) rfl oballGroupP17N28G0 oballGroupP17N28G1
      oballGroupP17N28G2 oballGroupP17N28G3 oballGroupP17N28G4 oballOutputP17N28,
    nodeChecks_of_five (s := nodeShift 17) rfl oballGroupP17N29G0 oballGroupP17N29G1
      oballGroupP17N29G2 oballGroupP17N29G3 oballGroupP17N29G4 oballOutputP17N29,
    nodeChecks_of_five (s := nodeShift 17) rfl oballGroupP17N30G0 oballGroupP17N30G1
      oballGroupP17N30G2 oballGroupP17N30G3 oballGroupP17N30G4 oballOutputP17N30,
    nodeChecks_of_five (s := nodeShift 17) rfl oballGroupP17N31G0 oballGroupP17N31G1
      oballGroupP17N31G2 oballGroupP17N31G3 oballGroupP17N31G4 oballOutputP17N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `17`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP17G0 : ℕ := kernel_nat% (panelSumNat 17 0 oballPanelOutP17)

/-- The literal of the block `0` of panel `17` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP17G0 :
    (oballPanelSumP17G0 : ℤ) = panelSumInt 17 0 oballPanelOutP17 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `17`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP17G1 : ℕ := kernel_nat% (panelSumNat 17 1 oballPanelOutP17)

/-- The literal of the block `1` of panel `17` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP17G1 :
    (oballPanelSumP17G1 : ℤ) = panelSumInt 17 1 oballPanelOutP17 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `17`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP17G2 : ℕ := kernel_nat% (panelSumNat 17 2 oballPanelOutP17)

/-- The literal of the block `2` of panel `17` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP17G2 :
    (oballPanelSumP17G2 : ℤ) = panelSumInt 17 2 oballPanelOutP17 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `17`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP17G3 : ℕ := kernel_nat% (panelSumNat 17 3 oballPanelOutP17)

/-- The literal of the block `3` of panel `17` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP17G3 :
    (oballPanelSumP17G3 : ℤ) = panelSumInt 17 3 oballPanelOutP17 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `17`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP17G4 : ℕ := kernel_nat% (panelSumNat 17 4 oballPanelOutP17)

/-- The literal of the block `4` of panel `17` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP17G4 :
    (oballPanelSumP17G4 : ℤ) = panelSumInt 17 4 oballPanelOutP17 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `17`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP17 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP17G0, oballPanelSumP17G1, oballPanelSumP17G2, oballPanelSumP17G3,
    oballPanelSumP17G4] g 0

/-- **The sums of the rule on panel `17`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 17` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP17 : ∀ g < 5, (oballPanelSumsP17 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 17 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 17 g fun i hi ↦ (oballPanelChecksP17 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP17G0, oballPanelSumEqP17G1, oballPanelSumEqP17G2,
    oballPanelSumEqP17G3, oballPanelSumEqP17G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
