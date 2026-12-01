/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P41Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P41Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P41Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P41Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P41Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P41Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P41Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P41Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `41`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `41` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP41` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP41` (one example): `NodeChecks 41 i (oballPanelOutP41 i)` for `i < 32`.
* `oballPanelSumP41G<g>`, `oballPanelSumEqP41G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP41`, `oballPanelPairSumP41` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 41` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 41` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP41N<i>G<g>`,
`oballOutputP41N<i>` of the node modules `P41Q0.lean` to `P41Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `41`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP41 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP41N0, oballOutP41N1, oballOutP41N2, oballOutP41N3, oballOutP41N4,
    oballOutP41N5, oballOutP41N6, oballOutP41N7, oballOutP41N8, oballOutP41N9,
    oballOutP41N10, oballOutP41N11, oballOutP41N12, oballOutP41N13, oballOutP41N14,
    oballOutP41N15, oballOutP41N16, oballOutP41N17, oballOutP41N18, oballOutP41N19,
    oballOutP41N20, oballOutP41N21, oballOutP41N22, oballOutP41N23, oballOutP41N24,
    oballOutP41N25, oballOutP41N26, oballOutP41N27, oballOutP41N28, oballOutP41N29,
    oballOutP41N30, oballOutP41N31] i 0

/-- **Every node of panel `41` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP41 : ∀ i < 32, NodeChecks 41 i (oballPanelOutP41 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 41) rfl oballGroupP41N0G0 oballGroupP41N0G1 oballGroupP41N0G2
      oballGroupP41N0G3 oballGroupP41N0G4 oballOutputP41N0,
    nodeChecks_of_five (s := nodeShift 41) rfl oballGroupP41N1G0 oballGroupP41N1G1 oballGroupP41N1G2
      oballGroupP41N1G3 oballGroupP41N1G4 oballOutputP41N1,
    nodeChecks_of_five (s := nodeShift 41) rfl oballGroupP41N2G0 oballGroupP41N2G1 oballGroupP41N2G2
      oballGroupP41N2G3 oballGroupP41N2G4 oballOutputP41N2,
    nodeChecks_of_five (s := nodeShift 41) rfl oballGroupP41N3G0 oballGroupP41N3G1 oballGroupP41N3G2
      oballGroupP41N3G3 oballGroupP41N3G4 oballOutputP41N3,
    nodeChecks_of_five (s := nodeShift 41) rfl oballGroupP41N4G0 oballGroupP41N4G1 oballGroupP41N4G2
      oballGroupP41N4G3 oballGroupP41N4G4 oballOutputP41N4,
    nodeChecks_of_five (s := nodeShift 41) rfl oballGroupP41N5G0 oballGroupP41N5G1 oballGroupP41N5G2
      oballGroupP41N5G3 oballGroupP41N5G4 oballOutputP41N5,
    nodeChecks_of_five (s := nodeShift 41) rfl oballGroupP41N6G0 oballGroupP41N6G1 oballGroupP41N6G2
      oballGroupP41N6G3 oballGroupP41N6G4 oballOutputP41N6,
    nodeChecks_of_five (s := nodeShift 41) rfl oballGroupP41N7G0 oballGroupP41N7G1 oballGroupP41N7G2
      oballGroupP41N7G3 oballGroupP41N7G4 oballOutputP41N7,
    nodeChecks_of_five (s := nodeShift 41) rfl oballGroupP41N8G0 oballGroupP41N8G1 oballGroupP41N8G2
      oballGroupP41N8G3 oballGroupP41N8G4 oballOutputP41N8,
    nodeChecks_of_five (s := nodeShift 41) rfl oballGroupP41N9G0 oballGroupP41N9G1 oballGroupP41N9G2
      oballGroupP41N9G3 oballGroupP41N9G4 oballOutputP41N9,
    nodeChecks_of_five (s := nodeShift 41) rfl oballGroupP41N10G0 oballGroupP41N10G1
      oballGroupP41N10G2 oballGroupP41N10G3 oballGroupP41N10G4 oballOutputP41N10,
    nodeChecks_of_five (s := nodeShift 41) rfl oballGroupP41N11G0 oballGroupP41N11G1
      oballGroupP41N11G2 oballGroupP41N11G3 oballGroupP41N11G4 oballOutputP41N11,
    nodeChecks_of_five (s := nodeShift 41) rfl oballGroupP41N12G0 oballGroupP41N12G1
      oballGroupP41N12G2 oballGroupP41N12G3 oballGroupP41N12G4 oballOutputP41N12,
    nodeChecks_of_five (s := nodeShift 41) rfl oballGroupP41N13G0 oballGroupP41N13G1
      oballGroupP41N13G2 oballGroupP41N13G3 oballGroupP41N13G4 oballOutputP41N13,
    nodeChecks_of_five (s := nodeShift 41) rfl oballGroupP41N14G0 oballGroupP41N14G1
      oballGroupP41N14G2 oballGroupP41N14G3 oballGroupP41N14G4 oballOutputP41N14,
    nodeChecks_of_five (s := nodeShift 41) rfl oballGroupP41N15G0 oballGroupP41N15G1
      oballGroupP41N15G2 oballGroupP41N15G3 oballGroupP41N15G4 oballOutputP41N15,
    nodeChecks_of_five (s := nodeShift 41) rfl oballGroupP41N16G0 oballGroupP41N16G1
      oballGroupP41N16G2 oballGroupP41N16G3 oballGroupP41N16G4 oballOutputP41N16,
    nodeChecks_of_five (s := nodeShift 41) rfl oballGroupP41N17G0 oballGroupP41N17G1
      oballGroupP41N17G2 oballGroupP41N17G3 oballGroupP41N17G4 oballOutputP41N17,
    nodeChecks_of_five (s := nodeShift 41) rfl oballGroupP41N18G0 oballGroupP41N18G1
      oballGroupP41N18G2 oballGroupP41N18G3 oballGroupP41N18G4 oballOutputP41N18,
    nodeChecks_of_five (s := nodeShift 41) rfl oballGroupP41N19G0 oballGroupP41N19G1
      oballGroupP41N19G2 oballGroupP41N19G3 oballGroupP41N19G4 oballOutputP41N19,
    nodeChecks_of_five (s := nodeShift 41) rfl oballGroupP41N20G0 oballGroupP41N20G1
      oballGroupP41N20G2 oballGroupP41N20G3 oballGroupP41N20G4 oballOutputP41N20,
    nodeChecks_of_five (s := nodeShift 41) rfl oballGroupP41N21G0 oballGroupP41N21G1
      oballGroupP41N21G2 oballGroupP41N21G3 oballGroupP41N21G4 oballOutputP41N21,
    nodeChecks_of_five (s := nodeShift 41) rfl oballGroupP41N22G0 oballGroupP41N22G1
      oballGroupP41N22G2 oballGroupP41N22G3 oballGroupP41N22G4 oballOutputP41N22,
    nodeChecks_of_five (s := nodeShift 41) rfl oballGroupP41N23G0 oballGroupP41N23G1
      oballGroupP41N23G2 oballGroupP41N23G3 oballGroupP41N23G4 oballOutputP41N23,
    nodeChecks_of_five (s := nodeShift 41) rfl oballGroupP41N24G0 oballGroupP41N24G1
      oballGroupP41N24G2 oballGroupP41N24G3 oballGroupP41N24G4 oballOutputP41N24,
    nodeChecks_of_five (s := nodeShift 41) rfl oballGroupP41N25G0 oballGroupP41N25G1
      oballGroupP41N25G2 oballGroupP41N25G3 oballGroupP41N25G4 oballOutputP41N25,
    nodeChecks_of_five (s := nodeShift 41) rfl oballGroupP41N26G0 oballGroupP41N26G1
      oballGroupP41N26G2 oballGroupP41N26G3 oballGroupP41N26G4 oballOutputP41N26,
    nodeChecks_of_five (s := nodeShift 41) rfl oballGroupP41N27G0 oballGroupP41N27G1
      oballGroupP41N27G2 oballGroupP41N27G3 oballGroupP41N27G4 oballOutputP41N27,
    nodeChecks_of_five (s := nodeShift 41) rfl oballGroupP41N28G0 oballGroupP41N28G1
      oballGroupP41N28G2 oballGroupP41N28G3 oballGroupP41N28G4 oballOutputP41N28,
    nodeChecks_of_five (s := nodeShift 41) rfl oballGroupP41N29G0 oballGroupP41N29G1
      oballGroupP41N29G2 oballGroupP41N29G3 oballGroupP41N29G4 oballOutputP41N29,
    nodeChecks_of_five (s := nodeShift 41) rfl oballGroupP41N30G0 oballGroupP41N30G1
      oballGroupP41N30G2 oballGroupP41N30G3 oballGroupP41N30G4 oballOutputP41N30,
    nodeChecks_of_five (s := nodeShift 41) rfl oballGroupP41N31G0 oballGroupP41N31G1
      oballGroupP41N31G2 oballGroupP41N31G3 oballGroupP41N31G4 oballOutputP41N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `41`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP41G0 : ℕ := kernel_nat% (panelSumNat 41 0 oballPanelOutP41)

/-- The literal of the block `0` of panel `41` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP41G0 :
    (oballPanelSumP41G0 : ℤ) = panelSumInt 41 0 oballPanelOutP41 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `41`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP41G1 : ℕ := kernel_nat% (panelSumNat 41 1 oballPanelOutP41)

/-- The literal of the block `1` of panel `41` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP41G1 :
    (oballPanelSumP41G1 : ℤ) = panelSumInt 41 1 oballPanelOutP41 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `41`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP41G2 : ℕ := kernel_nat% (panelSumNat 41 2 oballPanelOutP41)

/-- The literal of the block `2` of panel `41` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP41G2 :
    (oballPanelSumP41G2 : ℤ) = panelSumInt 41 2 oballPanelOutP41 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `41`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP41G3 : ℕ := kernel_nat% (panelSumNat 41 3 oballPanelOutP41)

/-- The literal of the block `3` of panel `41` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP41G3 :
    (oballPanelSumP41G3 : ℤ) = panelSumInt 41 3 oballPanelOutP41 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `41`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP41G4 : ℕ := kernel_nat% (panelSumNat 41 4 oballPanelOutP41)

/-- The literal of the block `4` of panel `41` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP41G4 :
    (oballPanelSumP41G4 : ℤ) = panelSumInt 41 4 oballPanelOutP41 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `41`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP41 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP41G0, oballPanelSumP41G1, oballPanelSumP41G2, oballPanelSumP41G3,
    oballPanelSumP41G4] g 0

/-- **The sums of the rule on panel `41`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 41` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP41 : ∀ g < 5, (oballPanelSumsP41 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 41 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 41 g fun i hi ↦ (oballPanelChecksP41 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP41G0, oballPanelSumEqP41G1, oballPanelSumEqP41G2,
    oballPanelSumEqP41G3, oballPanelSumEqP41G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
