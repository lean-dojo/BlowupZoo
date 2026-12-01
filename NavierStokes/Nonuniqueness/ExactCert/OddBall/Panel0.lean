/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P0Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P0Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P0Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P0Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P0Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P0Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P0Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P0Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `0`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `0` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP0` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP0` (one example): `NodeChecks 0 i (oballPanelOutP0 i)` for `i < 32`.
* `oballPanelSumP0G<g>`, `oballPanelSumEqP0G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP0`, `oballPanelPairSumP0` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 0` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 0` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP0N<i>G<g>`,
`oballOutputP0N<i>` of the node modules `P0Q0.lean` to `P0Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `0`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP0 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP0N0, oballOutP0N1, oballOutP0N2, oballOutP0N3, oballOutP0N4, oballOutP0N5,
    oballOutP0N6, oballOutP0N7, oballOutP0N8, oballOutP0N9, oballOutP0N10, oballOutP0N11,
    oballOutP0N12, oballOutP0N13, oballOutP0N14, oballOutP0N15, oballOutP0N16,
    oballOutP0N17, oballOutP0N18, oballOutP0N19, oballOutP0N20, oballOutP0N21,
    oballOutP0N22, oballOutP0N23, oballOutP0N24, oballOutP0N25, oballOutP0N26,
    oballOutP0N27, oballOutP0N28, oballOutP0N29, oballOutP0N30, oballOutP0N31] i 0

/-- **Every node of panel `0` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP0 : ∀ i < 32, NodeChecks 0 i (oballPanelOutP0 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 0) rfl oballGroupP0N0G0 oballGroupP0N0G1 oballGroupP0N0G2
      oballGroupP0N0G3 oballGroupP0N0G4 oballOutputP0N0,
    nodeChecks_of_five (s := nodeShift 0) rfl oballGroupP0N1G0 oballGroupP0N1G1 oballGroupP0N1G2
      oballGroupP0N1G3 oballGroupP0N1G4 oballOutputP0N1,
    nodeChecks_of_five (s := nodeShift 0) rfl oballGroupP0N2G0 oballGroupP0N2G1 oballGroupP0N2G2
      oballGroupP0N2G3 oballGroupP0N2G4 oballOutputP0N2,
    nodeChecks_of_five (s := nodeShift 0) rfl oballGroupP0N3G0 oballGroupP0N3G1 oballGroupP0N3G2
      oballGroupP0N3G3 oballGroupP0N3G4 oballOutputP0N3,
    nodeChecks_of_five (s := nodeShift 0) rfl oballGroupP0N4G0 oballGroupP0N4G1 oballGroupP0N4G2
      oballGroupP0N4G3 oballGroupP0N4G4 oballOutputP0N4,
    nodeChecks_of_five (s := nodeShift 0) rfl oballGroupP0N5G0 oballGroupP0N5G1 oballGroupP0N5G2
      oballGroupP0N5G3 oballGroupP0N5G4 oballOutputP0N5,
    nodeChecks_of_five (s := nodeShift 0) rfl oballGroupP0N6G0 oballGroupP0N6G1 oballGroupP0N6G2
      oballGroupP0N6G3 oballGroupP0N6G4 oballOutputP0N6,
    nodeChecks_of_five (s := nodeShift 0) rfl oballGroupP0N7G0 oballGroupP0N7G1 oballGroupP0N7G2
      oballGroupP0N7G3 oballGroupP0N7G4 oballOutputP0N7,
    nodeChecks_of_five (s := nodeShift 0) rfl oballGroupP0N8G0 oballGroupP0N8G1 oballGroupP0N8G2
      oballGroupP0N8G3 oballGroupP0N8G4 oballOutputP0N8,
    nodeChecks_of_five (s := nodeShift 0) rfl oballGroupP0N9G0 oballGroupP0N9G1 oballGroupP0N9G2
      oballGroupP0N9G3 oballGroupP0N9G4 oballOutputP0N9,
    nodeChecks_of_five (s := nodeShift 0) rfl oballGroupP0N10G0 oballGroupP0N10G1 oballGroupP0N10G2
      oballGroupP0N10G3 oballGroupP0N10G4 oballOutputP0N10,
    nodeChecks_of_five (s := nodeShift 0) rfl oballGroupP0N11G0 oballGroupP0N11G1 oballGroupP0N11G2
      oballGroupP0N11G3 oballGroupP0N11G4 oballOutputP0N11,
    nodeChecks_of_five (s := nodeShift 0) rfl oballGroupP0N12G0 oballGroupP0N12G1 oballGroupP0N12G2
      oballGroupP0N12G3 oballGroupP0N12G4 oballOutputP0N12,
    nodeChecks_of_five (s := nodeShift 0) rfl oballGroupP0N13G0 oballGroupP0N13G1 oballGroupP0N13G2
      oballGroupP0N13G3 oballGroupP0N13G4 oballOutputP0N13,
    nodeChecks_of_five (s := nodeShift 0) rfl oballGroupP0N14G0 oballGroupP0N14G1 oballGroupP0N14G2
      oballGroupP0N14G3 oballGroupP0N14G4 oballOutputP0N14,
    nodeChecks_of_five (s := nodeShift 0) rfl oballGroupP0N15G0 oballGroupP0N15G1 oballGroupP0N15G2
      oballGroupP0N15G3 oballGroupP0N15G4 oballOutputP0N15,
    nodeChecks_of_five (s := nodeShift 0) rfl oballGroupP0N16G0 oballGroupP0N16G1 oballGroupP0N16G2
      oballGroupP0N16G3 oballGroupP0N16G4 oballOutputP0N16,
    nodeChecks_of_five (s := nodeShift 0) rfl oballGroupP0N17G0 oballGroupP0N17G1 oballGroupP0N17G2
      oballGroupP0N17G3 oballGroupP0N17G4 oballOutputP0N17,
    nodeChecks_of_five (s := nodeShift 0) rfl oballGroupP0N18G0 oballGroupP0N18G1 oballGroupP0N18G2
      oballGroupP0N18G3 oballGroupP0N18G4 oballOutputP0N18,
    nodeChecks_of_five (s := nodeShift 0) rfl oballGroupP0N19G0 oballGroupP0N19G1 oballGroupP0N19G2
      oballGroupP0N19G3 oballGroupP0N19G4 oballOutputP0N19,
    nodeChecks_of_five (s := nodeShift 0) rfl oballGroupP0N20G0 oballGroupP0N20G1 oballGroupP0N20G2
      oballGroupP0N20G3 oballGroupP0N20G4 oballOutputP0N20,
    nodeChecks_of_five (s := nodeShift 0) rfl oballGroupP0N21G0 oballGroupP0N21G1 oballGroupP0N21G2
      oballGroupP0N21G3 oballGroupP0N21G4 oballOutputP0N21,
    nodeChecks_of_five (s := nodeShift 0) rfl oballGroupP0N22G0 oballGroupP0N22G1 oballGroupP0N22G2
      oballGroupP0N22G3 oballGroupP0N22G4 oballOutputP0N22,
    nodeChecks_of_five (s := nodeShift 0) rfl oballGroupP0N23G0 oballGroupP0N23G1 oballGroupP0N23G2
      oballGroupP0N23G3 oballGroupP0N23G4 oballOutputP0N23,
    nodeChecks_of_five (s := nodeShift 0) rfl oballGroupP0N24G0 oballGroupP0N24G1 oballGroupP0N24G2
      oballGroupP0N24G3 oballGroupP0N24G4 oballOutputP0N24,
    nodeChecks_of_five (s := nodeShift 0) rfl oballGroupP0N25G0 oballGroupP0N25G1 oballGroupP0N25G2
      oballGroupP0N25G3 oballGroupP0N25G4 oballOutputP0N25,
    nodeChecks_of_five (s := nodeShift 0) rfl oballGroupP0N26G0 oballGroupP0N26G1 oballGroupP0N26G2
      oballGroupP0N26G3 oballGroupP0N26G4 oballOutputP0N26,
    nodeChecks_of_five (s := nodeShift 0) rfl oballGroupP0N27G0 oballGroupP0N27G1 oballGroupP0N27G2
      oballGroupP0N27G3 oballGroupP0N27G4 oballOutputP0N27,
    nodeChecks_of_five (s := nodeShift 0) rfl oballGroupP0N28G0 oballGroupP0N28G1 oballGroupP0N28G2
      oballGroupP0N28G3 oballGroupP0N28G4 oballOutputP0N28,
    nodeChecks_of_five (s := nodeShift 0) rfl oballGroupP0N29G0 oballGroupP0N29G1 oballGroupP0N29G2
      oballGroupP0N29G3 oballGroupP0N29G4 oballOutputP0N29,
    nodeChecks_of_five (s := nodeShift 0) rfl oballGroupP0N30G0 oballGroupP0N30G1 oballGroupP0N30G2
      oballGroupP0N30G3 oballGroupP0N30G4 oballOutputP0N30,
    nodeChecks_of_five (s := nodeShift 0) rfl oballGroupP0N31G0 oballGroupP0N31G1 oballGroupP0N31G2
      oballGroupP0N31G3 oballGroupP0N31G4 oballOutputP0N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `0`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP0G0 : ℕ := kernel_nat% (panelSumNat 0 0 oballPanelOutP0)

/-- The literal of the block `0` of panel `0` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP0G0 :
    (oballPanelSumP0G0 : ℤ) = panelSumInt 0 0 oballPanelOutP0 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `0`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP0G1 : ℕ := kernel_nat% (panelSumNat 0 1 oballPanelOutP0)

/-- The literal of the block `1` of panel `0` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP0G1 :
    (oballPanelSumP0G1 : ℤ) = panelSumInt 0 1 oballPanelOutP0 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `0`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP0G2 : ℕ := kernel_nat% (panelSumNat 0 2 oballPanelOutP0)

/-- The literal of the block `2` of panel `0` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP0G2 :
    (oballPanelSumP0G2 : ℤ) = panelSumInt 0 2 oballPanelOutP0 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `0`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP0G3 : ℕ := kernel_nat% (panelSumNat 0 3 oballPanelOutP0)

/-- The literal of the block `3` of panel `0` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP0G3 :
    (oballPanelSumP0G3 : ℤ) = panelSumInt 0 3 oballPanelOutP0 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `0`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP0G4 : ℕ := kernel_nat% (panelSumNat 0 4 oballPanelOutP0)

/-- The literal of the block `4` of panel `0` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP0G4 :
    (oballPanelSumP0G4 : ℤ) = panelSumInt 0 4 oballPanelOutP0 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `0`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP0 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP0G0, oballPanelSumP0G1, oballPanelSumP0G2, oballPanelSumP0G3,
    oballPanelSumP0G4] g 0

/-- **The sums of the rule on panel `0`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 0` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP0 : ∀ g < 5, (oballPanelSumsP0 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 0 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 0 g fun i hi ↦ (oballPanelChecksP0 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP0G0, oballPanelSumEqP0G1, oballPanelSumEqP0G2, oballPanelSumEqP0G3,
    oballPanelSumEqP0G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
