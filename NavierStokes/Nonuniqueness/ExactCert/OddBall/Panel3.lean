/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P3Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P3Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P3Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P3Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P3Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P3Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P3Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P3Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `3`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `3` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP3` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP3` (one example): `NodeChecks 3 i (oballPanelOutP3 i)` for `i < 32`.
* `oballPanelSumP3G<g>`, `oballPanelSumEqP3G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP3`, `oballPanelPairSumP3` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 3` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 3` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP3N<i>G<g>`,
`oballOutputP3N<i>` of the node modules `P3Q0.lean` to `P3Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `3`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP3 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP3N0, oballOutP3N1, oballOutP3N2, oballOutP3N3, oballOutP3N4, oballOutP3N5,
    oballOutP3N6, oballOutP3N7, oballOutP3N8, oballOutP3N9, oballOutP3N10, oballOutP3N11,
    oballOutP3N12, oballOutP3N13, oballOutP3N14, oballOutP3N15, oballOutP3N16,
    oballOutP3N17, oballOutP3N18, oballOutP3N19, oballOutP3N20, oballOutP3N21,
    oballOutP3N22, oballOutP3N23, oballOutP3N24, oballOutP3N25, oballOutP3N26,
    oballOutP3N27, oballOutP3N28, oballOutP3N29, oballOutP3N30, oballOutP3N31] i 0

/-- **Every node of panel `3` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP3 : ∀ i < 32, NodeChecks 3 i (oballPanelOutP3 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 3) rfl oballGroupP3N0G0 oballGroupP3N0G1 oballGroupP3N0G2
      oballGroupP3N0G3 oballGroupP3N0G4 oballOutputP3N0,
    nodeChecks_of_five (s := nodeShift 3) rfl oballGroupP3N1G0 oballGroupP3N1G1 oballGroupP3N1G2
      oballGroupP3N1G3 oballGroupP3N1G4 oballOutputP3N1,
    nodeChecks_of_five (s := nodeShift 3) rfl oballGroupP3N2G0 oballGroupP3N2G1 oballGroupP3N2G2
      oballGroupP3N2G3 oballGroupP3N2G4 oballOutputP3N2,
    nodeChecks_of_five (s := nodeShift 3) rfl oballGroupP3N3G0 oballGroupP3N3G1 oballGroupP3N3G2
      oballGroupP3N3G3 oballGroupP3N3G4 oballOutputP3N3,
    nodeChecks_of_five (s := nodeShift 3) rfl oballGroupP3N4G0 oballGroupP3N4G1 oballGroupP3N4G2
      oballGroupP3N4G3 oballGroupP3N4G4 oballOutputP3N4,
    nodeChecks_of_five (s := nodeShift 3) rfl oballGroupP3N5G0 oballGroupP3N5G1 oballGroupP3N5G2
      oballGroupP3N5G3 oballGroupP3N5G4 oballOutputP3N5,
    nodeChecks_of_five (s := nodeShift 3) rfl oballGroupP3N6G0 oballGroupP3N6G1 oballGroupP3N6G2
      oballGroupP3N6G3 oballGroupP3N6G4 oballOutputP3N6,
    nodeChecks_of_five (s := nodeShift 3) rfl oballGroupP3N7G0 oballGroupP3N7G1 oballGroupP3N7G2
      oballGroupP3N7G3 oballGroupP3N7G4 oballOutputP3N7,
    nodeChecks_of_five (s := nodeShift 3) rfl oballGroupP3N8G0 oballGroupP3N8G1 oballGroupP3N8G2
      oballGroupP3N8G3 oballGroupP3N8G4 oballOutputP3N8,
    nodeChecks_of_five (s := nodeShift 3) rfl oballGroupP3N9G0 oballGroupP3N9G1 oballGroupP3N9G2
      oballGroupP3N9G3 oballGroupP3N9G4 oballOutputP3N9,
    nodeChecks_of_five (s := nodeShift 3) rfl oballGroupP3N10G0 oballGroupP3N10G1 oballGroupP3N10G2
      oballGroupP3N10G3 oballGroupP3N10G4 oballOutputP3N10,
    nodeChecks_of_five (s := nodeShift 3) rfl oballGroupP3N11G0 oballGroupP3N11G1 oballGroupP3N11G2
      oballGroupP3N11G3 oballGroupP3N11G4 oballOutputP3N11,
    nodeChecks_of_five (s := nodeShift 3) rfl oballGroupP3N12G0 oballGroupP3N12G1 oballGroupP3N12G2
      oballGroupP3N12G3 oballGroupP3N12G4 oballOutputP3N12,
    nodeChecks_of_five (s := nodeShift 3) rfl oballGroupP3N13G0 oballGroupP3N13G1 oballGroupP3N13G2
      oballGroupP3N13G3 oballGroupP3N13G4 oballOutputP3N13,
    nodeChecks_of_five (s := nodeShift 3) rfl oballGroupP3N14G0 oballGroupP3N14G1 oballGroupP3N14G2
      oballGroupP3N14G3 oballGroupP3N14G4 oballOutputP3N14,
    nodeChecks_of_five (s := nodeShift 3) rfl oballGroupP3N15G0 oballGroupP3N15G1 oballGroupP3N15G2
      oballGroupP3N15G3 oballGroupP3N15G4 oballOutputP3N15,
    nodeChecks_of_five (s := nodeShift 3) rfl oballGroupP3N16G0 oballGroupP3N16G1 oballGroupP3N16G2
      oballGroupP3N16G3 oballGroupP3N16G4 oballOutputP3N16,
    nodeChecks_of_five (s := nodeShift 3) rfl oballGroupP3N17G0 oballGroupP3N17G1 oballGroupP3N17G2
      oballGroupP3N17G3 oballGroupP3N17G4 oballOutputP3N17,
    nodeChecks_of_five (s := nodeShift 3) rfl oballGroupP3N18G0 oballGroupP3N18G1 oballGroupP3N18G2
      oballGroupP3N18G3 oballGroupP3N18G4 oballOutputP3N18,
    nodeChecks_of_five (s := nodeShift 3) rfl oballGroupP3N19G0 oballGroupP3N19G1 oballGroupP3N19G2
      oballGroupP3N19G3 oballGroupP3N19G4 oballOutputP3N19,
    nodeChecks_of_five (s := nodeShift 3) rfl oballGroupP3N20G0 oballGroupP3N20G1 oballGroupP3N20G2
      oballGroupP3N20G3 oballGroupP3N20G4 oballOutputP3N20,
    nodeChecks_of_five (s := nodeShift 3) rfl oballGroupP3N21G0 oballGroupP3N21G1 oballGroupP3N21G2
      oballGroupP3N21G3 oballGroupP3N21G4 oballOutputP3N21,
    nodeChecks_of_five (s := nodeShift 3) rfl oballGroupP3N22G0 oballGroupP3N22G1 oballGroupP3N22G2
      oballGroupP3N22G3 oballGroupP3N22G4 oballOutputP3N22,
    nodeChecks_of_five (s := nodeShift 3) rfl oballGroupP3N23G0 oballGroupP3N23G1 oballGroupP3N23G2
      oballGroupP3N23G3 oballGroupP3N23G4 oballOutputP3N23,
    nodeChecks_of_five (s := nodeShift 3) rfl oballGroupP3N24G0 oballGroupP3N24G1 oballGroupP3N24G2
      oballGroupP3N24G3 oballGroupP3N24G4 oballOutputP3N24,
    nodeChecks_of_five (s := nodeShift 3) rfl oballGroupP3N25G0 oballGroupP3N25G1 oballGroupP3N25G2
      oballGroupP3N25G3 oballGroupP3N25G4 oballOutputP3N25,
    nodeChecks_of_five (s := nodeShift 3) rfl oballGroupP3N26G0 oballGroupP3N26G1 oballGroupP3N26G2
      oballGroupP3N26G3 oballGroupP3N26G4 oballOutputP3N26,
    nodeChecks_of_five (s := nodeShift 3) rfl oballGroupP3N27G0 oballGroupP3N27G1 oballGroupP3N27G2
      oballGroupP3N27G3 oballGroupP3N27G4 oballOutputP3N27,
    nodeChecks_of_five (s := nodeShift 3) rfl oballGroupP3N28G0 oballGroupP3N28G1 oballGroupP3N28G2
      oballGroupP3N28G3 oballGroupP3N28G4 oballOutputP3N28,
    nodeChecks_of_five (s := nodeShift 3) rfl oballGroupP3N29G0 oballGroupP3N29G1 oballGroupP3N29G2
      oballGroupP3N29G3 oballGroupP3N29G4 oballOutputP3N29,
    nodeChecks_of_five (s := nodeShift 3) rfl oballGroupP3N30G0 oballGroupP3N30G1 oballGroupP3N30G2
      oballGroupP3N30G3 oballGroupP3N30G4 oballOutputP3N30,
    nodeChecks_of_five (s := nodeShift 3) rfl oballGroupP3N31G0 oballGroupP3N31G1 oballGroupP3N31G2
      oballGroupP3N31G3 oballGroupP3N31G4 oballOutputP3N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `3`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP3G0 : ℕ := kernel_nat% (panelSumNat 3 0 oballPanelOutP3)

/-- The literal of the block `0` of panel `3` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP3G0 :
    (oballPanelSumP3G0 : ℤ) = panelSumInt 3 0 oballPanelOutP3 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `3`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP3G1 : ℕ := kernel_nat% (panelSumNat 3 1 oballPanelOutP3)

/-- The literal of the block `1` of panel `3` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP3G1 :
    (oballPanelSumP3G1 : ℤ) = panelSumInt 3 1 oballPanelOutP3 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `3`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP3G2 : ℕ := kernel_nat% (panelSumNat 3 2 oballPanelOutP3)

/-- The literal of the block `2` of panel `3` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP3G2 :
    (oballPanelSumP3G2 : ℤ) = panelSumInt 3 2 oballPanelOutP3 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `3`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP3G3 : ℕ := kernel_nat% (panelSumNat 3 3 oballPanelOutP3)

/-- The literal of the block `3` of panel `3` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP3G3 :
    (oballPanelSumP3G3 : ℤ) = panelSumInt 3 3 oballPanelOutP3 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `3`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP3G4 : ℕ := kernel_nat% (panelSumNat 3 4 oballPanelOutP3)

/-- The literal of the block `4` of panel `3` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP3G4 :
    (oballPanelSumP3G4 : ℤ) = panelSumInt 3 4 oballPanelOutP3 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `3`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP3 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP3G0, oballPanelSumP3G1, oballPanelSumP3G2, oballPanelSumP3G3,
    oballPanelSumP3G4] g 0

/-- **The sums of the rule on panel `3`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 3` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP3 : ∀ g < 5, (oballPanelSumsP3 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 3 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 3 g fun i hi ↦ (oballPanelChecksP3 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP3G0, oballPanelSumEqP3G1, oballPanelSumEqP3G2, oballPanelSumEqP3G3,
    oballPanelSumEqP3G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
