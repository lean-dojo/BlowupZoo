/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P2Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P2Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P2Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P2Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P2Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P2Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P2Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P2Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `2`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `2` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP2` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP2` (one example): `NodeChecks 2 i (oballPanelOutP2 i)` for `i < 32`.
* `oballPanelSumP2G<g>`, `oballPanelSumEqP2G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP2`, `oballPanelPairSumP2` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 2` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 2` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP2N<i>G<g>`,
`oballOutputP2N<i>` of the node modules `P2Q0.lean` to `P2Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `2`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP2 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP2N0, oballOutP2N1, oballOutP2N2, oballOutP2N3, oballOutP2N4, oballOutP2N5,
    oballOutP2N6, oballOutP2N7, oballOutP2N8, oballOutP2N9, oballOutP2N10, oballOutP2N11,
    oballOutP2N12, oballOutP2N13, oballOutP2N14, oballOutP2N15, oballOutP2N16,
    oballOutP2N17, oballOutP2N18, oballOutP2N19, oballOutP2N20, oballOutP2N21,
    oballOutP2N22, oballOutP2N23, oballOutP2N24, oballOutP2N25, oballOutP2N26,
    oballOutP2N27, oballOutP2N28, oballOutP2N29, oballOutP2N30, oballOutP2N31] i 0

/-- **Every node of panel `2` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP2 : ∀ i < 32, NodeChecks 2 i (oballPanelOutP2 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 2) rfl oballGroupP2N0G0 oballGroupP2N0G1 oballGroupP2N0G2
      oballGroupP2N0G3 oballGroupP2N0G4 oballOutputP2N0,
    nodeChecks_of_five (s := nodeShift 2) rfl oballGroupP2N1G0 oballGroupP2N1G1 oballGroupP2N1G2
      oballGroupP2N1G3 oballGroupP2N1G4 oballOutputP2N1,
    nodeChecks_of_five (s := nodeShift 2) rfl oballGroupP2N2G0 oballGroupP2N2G1 oballGroupP2N2G2
      oballGroupP2N2G3 oballGroupP2N2G4 oballOutputP2N2,
    nodeChecks_of_five (s := nodeShift 2) rfl oballGroupP2N3G0 oballGroupP2N3G1 oballGroupP2N3G2
      oballGroupP2N3G3 oballGroupP2N3G4 oballOutputP2N3,
    nodeChecks_of_five (s := nodeShift 2) rfl oballGroupP2N4G0 oballGroupP2N4G1 oballGroupP2N4G2
      oballGroupP2N4G3 oballGroupP2N4G4 oballOutputP2N4,
    nodeChecks_of_five (s := nodeShift 2) rfl oballGroupP2N5G0 oballGroupP2N5G1 oballGroupP2N5G2
      oballGroupP2N5G3 oballGroupP2N5G4 oballOutputP2N5,
    nodeChecks_of_five (s := nodeShift 2) rfl oballGroupP2N6G0 oballGroupP2N6G1 oballGroupP2N6G2
      oballGroupP2N6G3 oballGroupP2N6G4 oballOutputP2N6,
    nodeChecks_of_five (s := nodeShift 2) rfl oballGroupP2N7G0 oballGroupP2N7G1 oballGroupP2N7G2
      oballGroupP2N7G3 oballGroupP2N7G4 oballOutputP2N7,
    nodeChecks_of_five (s := nodeShift 2) rfl oballGroupP2N8G0 oballGroupP2N8G1 oballGroupP2N8G2
      oballGroupP2N8G3 oballGroupP2N8G4 oballOutputP2N8,
    nodeChecks_of_five (s := nodeShift 2) rfl oballGroupP2N9G0 oballGroupP2N9G1 oballGroupP2N9G2
      oballGroupP2N9G3 oballGroupP2N9G4 oballOutputP2N9,
    nodeChecks_of_five (s := nodeShift 2) rfl oballGroupP2N10G0 oballGroupP2N10G1 oballGroupP2N10G2
      oballGroupP2N10G3 oballGroupP2N10G4 oballOutputP2N10,
    nodeChecks_of_five (s := nodeShift 2) rfl oballGroupP2N11G0 oballGroupP2N11G1 oballGroupP2N11G2
      oballGroupP2N11G3 oballGroupP2N11G4 oballOutputP2N11,
    nodeChecks_of_five (s := nodeShift 2) rfl oballGroupP2N12G0 oballGroupP2N12G1 oballGroupP2N12G2
      oballGroupP2N12G3 oballGroupP2N12G4 oballOutputP2N12,
    nodeChecks_of_five (s := nodeShift 2) rfl oballGroupP2N13G0 oballGroupP2N13G1 oballGroupP2N13G2
      oballGroupP2N13G3 oballGroupP2N13G4 oballOutputP2N13,
    nodeChecks_of_five (s := nodeShift 2) rfl oballGroupP2N14G0 oballGroupP2N14G1 oballGroupP2N14G2
      oballGroupP2N14G3 oballGroupP2N14G4 oballOutputP2N14,
    nodeChecks_of_five (s := nodeShift 2) rfl oballGroupP2N15G0 oballGroupP2N15G1 oballGroupP2N15G2
      oballGroupP2N15G3 oballGroupP2N15G4 oballOutputP2N15,
    nodeChecks_of_five (s := nodeShift 2) rfl oballGroupP2N16G0 oballGroupP2N16G1 oballGroupP2N16G2
      oballGroupP2N16G3 oballGroupP2N16G4 oballOutputP2N16,
    nodeChecks_of_five (s := nodeShift 2) rfl oballGroupP2N17G0 oballGroupP2N17G1 oballGroupP2N17G2
      oballGroupP2N17G3 oballGroupP2N17G4 oballOutputP2N17,
    nodeChecks_of_five (s := nodeShift 2) rfl oballGroupP2N18G0 oballGroupP2N18G1 oballGroupP2N18G2
      oballGroupP2N18G3 oballGroupP2N18G4 oballOutputP2N18,
    nodeChecks_of_five (s := nodeShift 2) rfl oballGroupP2N19G0 oballGroupP2N19G1 oballGroupP2N19G2
      oballGroupP2N19G3 oballGroupP2N19G4 oballOutputP2N19,
    nodeChecks_of_five (s := nodeShift 2) rfl oballGroupP2N20G0 oballGroupP2N20G1 oballGroupP2N20G2
      oballGroupP2N20G3 oballGroupP2N20G4 oballOutputP2N20,
    nodeChecks_of_five (s := nodeShift 2) rfl oballGroupP2N21G0 oballGroupP2N21G1 oballGroupP2N21G2
      oballGroupP2N21G3 oballGroupP2N21G4 oballOutputP2N21,
    nodeChecks_of_five (s := nodeShift 2) rfl oballGroupP2N22G0 oballGroupP2N22G1 oballGroupP2N22G2
      oballGroupP2N22G3 oballGroupP2N22G4 oballOutputP2N22,
    nodeChecks_of_five (s := nodeShift 2) rfl oballGroupP2N23G0 oballGroupP2N23G1 oballGroupP2N23G2
      oballGroupP2N23G3 oballGroupP2N23G4 oballOutputP2N23,
    nodeChecks_of_five (s := nodeShift 2) rfl oballGroupP2N24G0 oballGroupP2N24G1 oballGroupP2N24G2
      oballGroupP2N24G3 oballGroupP2N24G4 oballOutputP2N24,
    nodeChecks_of_five (s := nodeShift 2) rfl oballGroupP2N25G0 oballGroupP2N25G1 oballGroupP2N25G2
      oballGroupP2N25G3 oballGroupP2N25G4 oballOutputP2N25,
    nodeChecks_of_five (s := nodeShift 2) rfl oballGroupP2N26G0 oballGroupP2N26G1 oballGroupP2N26G2
      oballGroupP2N26G3 oballGroupP2N26G4 oballOutputP2N26,
    nodeChecks_of_five (s := nodeShift 2) rfl oballGroupP2N27G0 oballGroupP2N27G1 oballGroupP2N27G2
      oballGroupP2N27G3 oballGroupP2N27G4 oballOutputP2N27,
    nodeChecks_of_five (s := nodeShift 2) rfl oballGroupP2N28G0 oballGroupP2N28G1 oballGroupP2N28G2
      oballGroupP2N28G3 oballGroupP2N28G4 oballOutputP2N28,
    nodeChecks_of_five (s := nodeShift 2) rfl oballGroupP2N29G0 oballGroupP2N29G1 oballGroupP2N29G2
      oballGroupP2N29G3 oballGroupP2N29G4 oballOutputP2N29,
    nodeChecks_of_five (s := nodeShift 2) rfl oballGroupP2N30G0 oballGroupP2N30G1 oballGroupP2N30G2
      oballGroupP2N30G3 oballGroupP2N30G4 oballOutputP2N30,
    nodeChecks_of_five (s := nodeShift 2) rfl oballGroupP2N31G0 oballGroupP2N31G1 oballGroupP2N31G2
      oballGroupP2N31G3 oballGroupP2N31G4 oballOutputP2N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `2`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP2G0 : ℕ := kernel_nat% (panelSumNat 2 0 oballPanelOutP2)

/-- The literal of the block `0` of panel `2` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP2G0 :
    (oballPanelSumP2G0 : ℤ) = panelSumInt 2 0 oballPanelOutP2 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `2`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP2G1 : ℕ := kernel_nat% (panelSumNat 2 1 oballPanelOutP2)

/-- The literal of the block `1` of panel `2` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP2G1 :
    (oballPanelSumP2G1 : ℤ) = panelSumInt 2 1 oballPanelOutP2 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `2`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP2G2 : ℕ := kernel_nat% (panelSumNat 2 2 oballPanelOutP2)

/-- The literal of the block `2` of panel `2` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP2G2 :
    (oballPanelSumP2G2 : ℤ) = panelSumInt 2 2 oballPanelOutP2 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `2`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP2G3 : ℕ := kernel_nat% (panelSumNat 2 3 oballPanelOutP2)

/-- The literal of the block `3` of panel `2` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP2G3 :
    (oballPanelSumP2G3 : ℤ) = panelSumInt 2 3 oballPanelOutP2 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `2`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP2G4 : ℕ := kernel_nat% (panelSumNat 2 4 oballPanelOutP2)

/-- The literal of the block `4` of panel `2` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP2G4 :
    (oballPanelSumP2G4 : ℤ) = panelSumInt 2 4 oballPanelOutP2 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `2`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP2 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP2G0, oballPanelSumP2G1, oballPanelSumP2G2, oballPanelSumP2G3,
    oballPanelSumP2G4] g 0

/-- **The sums of the rule on panel `2`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 2` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP2 : ∀ g < 5, (oballPanelSumsP2 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 2 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 2 g fun i hi ↦ (oballPanelChecksP2 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP2G0, oballPanelSumEqP2G1, oballPanelSumEqP2G2, oballPanelSumEqP2G3,
    oballPanelSumEqP2G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
