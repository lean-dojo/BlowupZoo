/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P48Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P48Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P48Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P48Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P48Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P48Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P48Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P48Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `48`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `48` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP48` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP48` (one example): `NodeChecks 48 i (oballPanelOutP48 i)` for `i < 32`.
* `oballPanelSumP48G<g>`, `oballPanelSumEqP48G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP48`, `oballPanelPairSumP48` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 48` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 48` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP48N<i>G<g>`,
`oballOutputP48N<i>` of the node modules `P48Q0.lean` to `P48Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `48`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP48 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP48N0, oballOutP48N1, oballOutP48N2, oballOutP48N3, oballOutP48N4,
    oballOutP48N5, oballOutP48N6, oballOutP48N7, oballOutP48N8, oballOutP48N9,
    oballOutP48N10, oballOutP48N11, oballOutP48N12, oballOutP48N13, oballOutP48N14,
    oballOutP48N15, oballOutP48N16, oballOutP48N17, oballOutP48N18, oballOutP48N19,
    oballOutP48N20, oballOutP48N21, oballOutP48N22, oballOutP48N23, oballOutP48N24,
    oballOutP48N25, oballOutP48N26, oballOutP48N27, oballOutP48N28, oballOutP48N29,
    oballOutP48N30, oballOutP48N31] i 0

/-- **Every node of panel `48` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP48 : ∀ i < 32, NodeChecks 48 i (oballPanelOutP48 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 48) rfl oballGroupP48N0G0 oballGroupP48N0G1 oballGroupP48N0G2
      oballGroupP48N0G3 oballGroupP48N0G4 oballOutputP48N0,
    nodeChecks_of_five (s := nodeShift 48) rfl oballGroupP48N1G0 oballGroupP48N1G1 oballGroupP48N1G2
      oballGroupP48N1G3 oballGroupP48N1G4 oballOutputP48N1,
    nodeChecks_of_five (s := nodeShift 48) rfl oballGroupP48N2G0 oballGroupP48N2G1 oballGroupP48N2G2
      oballGroupP48N2G3 oballGroupP48N2G4 oballOutputP48N2,
    nodeChecks_of_five (s := nodeShift 48) rfl oballGroupP48N3G0 oballGroupP48N3G1 oballGroupP48N3G2
      oballGroupP48N3G3 oballGroupP48N3G4 oballOutputP48N3,
    nodeChecks_of_five (s := nodeShift 48) rfl oballGroupP48N4G0 oballGroupP48N4G1 oballGroupP48N4G2
      oballGroupP48N4G3 oballGroupP48N4G4 oballOutputP48N4,
    nodeChecks_of_five (s := nodeShift 48) rfl oballGroupP48N5G0 oballGroupP48N5G1 oballGroupP48N5G2
      oballGroupP48N5G3 oballGroupP48N5G4 oballOutputP48N5,
    nodeChecks_of_five (s := nodeShift 48) rfl oballGroupP48N6G0 oballGroupP48N6G1 oballGroupP48N6G2
      oballGroupP48N6G3 oballGroupP48N6G4 oballOutputP48N6,
    nodeChecks_of_five (s := nodeShift 48) rfl oballGroupP48N7G0 oballGroupP48N7G1 oballGroupP48N7G2
      oballGroupP48N7G3 oballGroupP48N7G4 oballOutputP48N7,
    nodeChecks_of_five (s := nodeShift 48) rfl oballGroupP48N8G0 oballGroupP48N8G1 oballGroupP48N8G2
      oballGroupP48N8G3 oballGroupP48N8G4 oballOutputP48N8,
    nodeChecks_of_five (s := nodeShift 48) rfl oballGroupP48N9G0 oballGroupP48N9G1 oballGroupP48N9G2
      oballGroupP48N9G3 oballGroupP48N9G4 oballOutputP48N9,
    nodeChecks_of_five (s := nodeShift 48) rfl oballGroupP48N10G0 oballGroupP48N10G1
      oballGroupP48N10G2 oballGroupP48N10G3 oballGroupP48N10G4 oballOutputP48N10,
    nodeChecks_of_five (s := nodeShift 48) rfl oballGroupP48N11G0 oballGroupP48N11G1
      oballGroupP48N11G2 oballGroupP48N11G3 oballGroupP48N11G4 oballOutputP48N11,
    nodeChecks_of_five (s := nodeShift 48) rfl oballGroupP48N12G0 oballGroupP48N12G1
      oballGroupP48N12G2 oballGroupP48N12G3 oballGroupP48N12G4 oballOutputP48N12,
    nodeChecks_of_five (s := nodeShift 48) rfl oballGroupP48N13G0 oballGroupP48N13G1
      oballGroupP48N13G2 oballGroupP48N13G3 oballGroupP48N13G4 oballOutputP48N13,
    nodeChecks_of_five (s := nodeShift 48) rfl oballGroupP48N14G0 oballGroupP48N14G1
      oballGroupP48N14G2 oballGroupP48N14G3 oballGroupP48N14G4 oballOutputP48N14,
    nodeChecks_of_five (s := nodeShift 48) rfl oballGroupP48N15G0 oballGroupP48N15G1
      oballGroupP48N15G2 oballGroupP48N15G3 oballGroupP48N15G4 oballOutputP48N15,
    nodeChecks_of_five (s := nodeShift 48) rfl oballGroupP48N16G0 oballGroupP48N16G1
      oballGroupP48N16G2 oballGroupP48N16G3 oballGroupP48N16G4 oballOutputP48N16,
    nodeChecks_of_five (s := nodeShift 48) rfl oballGroupP48N17G0 oballGroupP48N17G1
      oballGroupP48N17G2 oballGroupP48N17G3 oballGroupP48N17G4 oballOutputP48N17,
    nodeChecks_of_five (s := nodeShift 48) rfl oballGroupP48N18G0 oballGroupP48N18G1
      oballGroupP48N18G2 oballGroupP48N18G3 oballGroupP48N18G4 oballOutputP48N18,
    nodeChecks_of_five (s := nodeShift 48) rfl oballGroupP48N19G0 oballGroupP48N19G1
      oballGroupP48N19G2 oballGroupP48N19G3 oballGroupP48N19G4 oballOutputP48N19,
    nodeChecks_of_five (s := nodeShift 48) rfl oballGroupP48N20G0 oballGroupP48N20G1
      oballGroupP48N20G2 oballGroupP48N20G3 oballGroupP48N20G4 oballOutputP48N20,
    nodeChecks_of_five (s := nodeShift 48) rfl oballGroupP48N21G0 oballGroupP48N21G1
      oballGroupP48N21G2 oballGroupP48N21G3 oballGroupP48N21G4 oballOutputP48N21,
    nodeChecks_of_five (s := nodeShift 48) rfl oballGroupP48N22G0 oballGroupP48N22G1
      oballGroupP48N22G2 oballGroupP48N22G3 oballGroupP48N22G4 oballOutputP48N22,
    nodeChecks_of_five (s := nodeShift 48) rfl oballGroupP48N23G0 oballGroupP48N23G1
      oballGroupP48N23G2 oballGroupP48N23G3 oballGroupP48N23G4 oballOutputP48N23,
    nodeChecks_of_five (s := nodeShift 48) rfl oballGroupP48N24G0 oballGroupP48N24G1
      oballGroupP48N24G2 oballGroupP48N24G3 oballGroupP48N24G4 oballOutputP48N24,
    nodeChecks_of_five (s := nodeShift 48) rfl oballGroupP48N25G0 oballGroupP48N25G1
      oballGroupP48N25G2 oballGroupP48N25G3 oballGroupP48N25G4 oballOutputP48N25,
    nodeChecks_of_five (s := nodeShift 48) rfl oballGroupP48N26G0 oballGroupP48N26G1
      oballGroupP48N26G2 oballGroupP48N26G3 oballGroupP48N26G4 oballOutputP48N26,
    nodeChecks_of_five (s := nodeShift 48) rfl oballGroupP48N27G0 oballGroupP48N27G1
      oballGroupP48N27G2 oballGroupP48N27G3 oballGroupP48N27G4 oballOutputP48N27,
    nodeChecks_of_five (s := nodeShift 48) rfl oballGroupP48N28G0 oballGroupP48N28G1
      oballGroupP48N28G2 oballGroupP48N28G3 oballGroupP48N28G4 oballOutputP48N28,
    nodeChecks_of_five (s := nodeShift 48) rfl oballGroupP48N29G0 oballGroupP48N29G1
      oballGroupP48N29G2 oballGroupP48N29G3 oballGroupP48N29G4 oballOutputP48N29,
    nodeChecks_of_five (s := nodeShift 48) rfl oballGroupP48N30G0 oballGroupP48N30G1
      oballGroupP48N30G2 oballGroupP48N30G3 oballGroupP48N30G4 oballOutputP48N30,
    nodeChecks_of_five (s := nodeShift 48) rfl oballGroupP48N31G0 oballGroupP48N31G1
      oballGroupP48N31G2 oballGroupP48N31G3 oballGroupP48N31G4 oballOutputP48N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `48`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP48G0 : ℕ := kernel_nat% (panelSumNat 48 0 oballPanelOutP48)

/-- The literal of the block `0` of panel `48` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP48G0 :
    (oballPanelSumP48G0 : ℤ) = panelSumInt 48 0 oballPanelOutP48 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `48`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP48G1 : ℕ := kernel_nat% (panelSumNat 48 1 oballPanelOutP48)

/-- The literal of the block `1` of panel `48` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP48G1 :
    (oballPanelSumP48G1 : ℤ) = panelSumInt 48 1 oballPanelOutP48 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `48`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP48G2 : ℕ := kernel_nat% (panelSumNat 48 2 oballPanelOutP48)

/-- The literal of the block `2` of panel `48` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP48G2 :
    (oballPanelSumP48G2 : ℤ) = panelSumInt 48 2 oballPanelOutP48 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `48`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP48G3 : ℕ := kernel_nat% (panelSumNat 48 3 oballPanelOutP48)

/-- The literal of the block `3` of panel `48` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP48G3 :
    (oballPanelSumP48G3 : ℤ) = panelSumInt 48 3 oballPanelOutP48 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `48`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP48G4 : ℕ := kernel_nat% (panelSumNat 48 4 oballPanelOutP48)

/-- The literal of the block `4` of panel `48` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP48G4 :
    (oballPanelSumP48G4 : ℤ) = panelSumInt 48 4 oballPanelOutP48 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `48`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP48 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP48G0, oballPanelSumP48G1, oballPanelSumP48G2, oballPanelSumP48G3,
    oballPanelSumP48G4] g 0

/-- **The sums of the rule on panel `48`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 48` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP48 : ∀ g < 5, (oballPanelSumsP48 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 48 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 48 g fun i hi ↦ (oballPanelChecksP48 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP48G0, oballPanelSumEqP48G1, oballPanelSumEqP48G2,
    oballPanelSumEqP48G3, oballPanelSumEqP48G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
