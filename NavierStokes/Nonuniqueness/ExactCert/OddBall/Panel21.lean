/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P21Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P21Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P21Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P21Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P21Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P21Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P21Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P21Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `21`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `21` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP21` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP21` (one example): `NodeChecks 21 i (oballPanelOutP21 i)` for `i < 32`.
* `oballPanelSumP21G<g>`, `oballPanelSumEqP21G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP21`, `oballPanelPairSumP21` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 21` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 21` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP21N<i>G<g>`,
`oballOutputP21N<i>` of the node modules `P21Q0.lean` to `P21Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `21`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP21 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP21N0, oballOutP21N1, oballOutP21N2, oballOutP21N3, oballOutP21N4,
    oballOutP21N5, oballOutP21N6, oballOutP21N7, oballOutP21N8, oballOutP21N9,
    oballOutP21N10, oballOutP21N11, oballOutP21N12, oballOutP21N13, oballOutP21N14,
    oballOutP21N15, oballOutP21N16, oballOutP21N17, oballOutP21N18, oballOutP21N19,
    oballOutP21N20, oballOutP21N21, oballOutP21N22, oballOutP21N23, oballOutP21N24,
    oballOutP21N25, oballOutP21N26, oballOutP21N27, oballOutP21N28, oballOutP21N29,
    oballOutP21N30, oballOutP21N31] i 0

/-- **Every node of panel `21` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP21 : ∀ i < 32, NodeChecks 21 i (oballPanelOutP21 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 21) rfl oballGroupP21N0G0 oballGroupP21N0G1 oballGroupP21N0G2
      oballGroupP21N0G3 oballGroupP21N0G4 oballOutputP21N0,
    nodeChecks_of_five (s := nodeShift 21) rfl oballGroupP21N1G0 oballGroupP21N1G1 oballGroupP21N1G2
      oballGroupP21N1G3 oballGroupP21N1G4 oballOutputP21N1,
    nodeChecks_of_five (s := nodeShift 21) rfl oballGroupP21N2G0 oballGroupP21N2G1 oballGroupP21N2G2
      oballGroupP21N2G3 oballGroupP21N2G4 oballOutputP21N2,
    nodeChecks_of_five (s := nodeShift 21) rfl oballGroupP21N3G0 oballGroupP21N3G1 oballGroupP21N3G2
      oballGroupP21N3G3 oballGroupP21N3G4 oballOutputP21N3,
    nodeChecks_of_five (s := nodeShift 21) rfl oballGroupP21N4G0 oballGroupP21N4G1 oballGroupP21N4G2
      oballGroupP21N4G3 oballGroupP21N4G4 oballOutputP21N4,
    nodeChecks_of_five (s := nodeShift 21) rfl oballGroupP21N5G0 oballGroupP21N5G1 oballGroupP21N5G2
      oballGroupP21N5G3 oballGroupP21N5G4 oballOutputP21N5,
    nodeChecks_of_five (s := nodeShift 21) rfl oballGroupP21N6G0 oballGroupP21N6G1 oballGroupP21N6G2
      oballGroupP21N6G3 oballGroupP21N6G4 oballOutputP21N6,
    nodeChecks_of_five (s := nodeShift 21) rfl oballGroupP21N7G0 oballGroupP21N7G1 oballGroupP21N7G2
      oballGroupP21N7G3 oballGroupP21N7G4 oballOutputP21N7,
    nodeChecks_of_five (s := nodeShift 21) rfl oballGroupP21N8G0 oballGroupP21N8G1 oballGroupP21N8G2
      oballGroupP21N8G3 oballGroupP21N8G4 oballOutputP21N8,
    nodeChecks_of_five (s := nodeShift 21) rfl oballGroupP21N9G0 oballGroupP21N9G1 oballGroupP21N9G2
      oballGroupP21N9G3 oballGroupP21N9G4 oballOutputP21N9,
    nodeChecks_of_five (s := nodeShift 21) rfl oballGroupP21N10G0 oballGroupP21N10G1
      oballGroupP21N10G2 oballGroupP21N10G3 oballGroupP21N10G4 oballOutputP21N10,
    nodeChecks_of_five (s := nodeShift 21) rfl oballGroupP21N11G0 oballGroupP21N11G1
      oballGroupP21N11G2 oballGroupP21N11G3 oballGroupP21N11G4 oballOutputP21N11,
    nodeChecks_of_five (s := nodeShift 21) rfl oballGroupP21N12G0 oballGroupP21N12G1
      oballGroupP21N12G2 oballGroupP21N12G3 oballGroupP21N12G4 oballOutputP21N12,
    nodeChecks_of_five (s := nodeShift 21) rfl oballGroupP21N13G0 oballGroupP21N13G1
      oballGroupP21N13G2 oballGroupP21N13G3 oballGroupP21N13G4 oballOutputP21N13,
    nodeChecks_of_five (s := nodeShift 21) rfl oballGroupP21N14G0 oballGroupP21N14G1
      oballGroupP21N14G2 oballGroupP21N14G3 oballGroupP21N14G4 oballOutputP21N14,
    nodeChecks_of_five (s := nodeShift 21) rfl oballGroupP21N15G0 oballGroupP21N15G1
      oballGroupP21N15G2 oballGroupP21N15G3 oballGroupP21N15G4 oballOutputP21N15,
    nodeChecks_of_five (s := nodeShift 21) rfl oballGroupP21N16G0 oballGroupP21N16G1
      oballGroupP21N16G2 oballGroupP21N16G3 oballGroupP21N16G4 oballOutputP21N16,
    nodeChecks_of_five (s := nodeShift 21) rfl oballGroupP21N17G0 oballGroupP21N17G1
      oballGroupP21N17G2 oballGroupP21N17G3 oballGroupP21N17G4 oballOutputP21N17,
    nodeChecks_of_five (s := nodeShift 21) rfl oballGroupP21N18G0 oballGroupP21N18G1
      oballGroupP21N18G2 oballGroupP21N18G3 oballGroupP21N18G4 oballOutputP21N18,
    nodeChecks_of_five (s := nodeShift 21) rfl oballGroupP21N19G0 oballGroupP21N19G1
      oballGroupP21N19G2 oballGroupP21N19G3 oballGroupP21N19G4 oballOutputP21N19,
    nodeChecks_of_five (s := nodeShift 21) rfl oballGroupP21N20G0 oballGroupP21N20G1
      oballGroupP21N20G2 oballGroupP21N20G3 oballGroupP21N20G4 oballOutputP21N20,
    nodeChecks_of_five (s := nodeShift 21) rfl oballGroupP21N21G0 oballGroupP21N21G1
      oballGroupP21N21G2 oballGroupP21N21G3 oballGroupP21N21G4 oballOutputP21N21,
    nodeChecks_of_five (s := nodeShift 21) rfl oballGroupP21N22G0 oballGroupP21N22G1
      oballGroupP21N22G2 oballGroupP21N22G3 oballGroupP21N22G4 oballOutputP21N22,
    nodeChecks_of_five (s := nodeShift 21) rfl oballGroupP21N23G0 oballGroupP21N23G1
      oballGroupP21N23G2 oballGroupP21N23G3 oballGroupP21N23G4 oballOutputP21N23,
    nodeChecks_of_five (s := nodeShift 21) rfl oballGroupP21N24G0 oballGroupP21N24G1
      oballGroupP21N24G2 oballGroupP21N24G3 oballGroupP21N24G4 oballOutputP21N24,
    nodeChecks_of_five (s := nodeShift 21) rfl oballGroupP21N25G0 oballGroupP21N25G1
      oballGroupP21N25G2 oballGroupP21N25G3 oballGroupP21N25G4 oballOutputP21N25,
    nodeChecks_of_five (s := nodeShift 21) rfl oballGroupP21N26G0 oballGroupP21N26G1
      oballGroupP21N26G2 oballGroupP21N26G3 oballGroupP21N26G4 oballOutputP21N26,
    nodeChecks_of_five (s := nodeShift 21) rfl oballGroupP21N27G0 oballGroupP21N27G1
      oballGroupP21N27G2 oballGroupP21N27G3 oballGroupP21N27G4 oballOutputP21N27,
    nodeChecks_of_five (s := nodeShift 21) rfl oballGroupP21N28G0 oballGroupP21N28G1
      oballGroupP21N28G2 oballGroupP21N28G3 oballGroupP21N28G4 oballOutputP21N28,
    nodeChecks_of_five (s := nodeShift 21) rfl oballGroupP21N29G0 oballGroupP21N29G1
      oballGroupP21N29G2 oballGroupP21N29G3 oballGroupP21N29G4 oballOutputP21N29,
    nodeChecks_of_five (s := nodeShift 21) rfl oballGroupP21N30G0 oballGroupP21N30G1
      oballGroupP21N30G2 oballGroupP21N30G3 oballGroupP21N30G4 oballOutputP21N30,
    nodeChecks_of_five (s := nodeShift 21) rfl oballGroupP21N31G0 oballGroupP21N31G1
      oballGroupP21N31G2 oballGroupP21N31G3 oballGroupP21N31G4 oballOutputP21N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `21`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP21G0 : ℕ := kernel_nat% (panelSumNat 21 0 oballPanelOutP21)

/-- The literal of the block `0` of panel `21` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP21G0 :
    (oballPanelSumP21G0 : ℤ) = panelSumInt 21 0 oballPanelOutP21 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `21`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP21G1 : ℕ := kernel_nat% (panelSumNat 21 1 oballPanelOutP21)

/-- The literal of the block `1` of panel `21` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP21G1 :
    (oballPanelSumP21G1 : ℤ) = panelSumInt 21 1 oballPanelOutP21 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `21`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP21G2 : ℕ := kernel_nat% (panelSumNat 21 2 oballPanelOutP21)

/-- The literal of the block `2` of panel `21` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP21G2 :
    (oballPanelSumP21G2 : ℤ) = panelSumInt 21 2 oballPanelOutP21 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `21`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP21G3 : ℕ := kernel_nat% (panelSumNat 21 3 oballPanelOutP21)

/-- The literal of the block `3` of panel `21` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP21G3 :
    (oballPanelSumP21G3 : ℤ) = panelSumInt 21 3 oballPanelOutP21 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `21`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP21G4 : ℕ := kernel_nat% (panelSumNat 21 4 oballPanelOutP21)

/-- The literal of the block `4` of panel `21` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP21G4 :
    (oballPanelSumP21G4 : ℤ) = panelSumInt 21 4 oballPanelOutP21 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `21`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP21 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP21G0, oballPanelSumP21G1, oballPanelSumP21G2, oballPanelSumP21G3,
    oballPanelSumP21G4] g 0

/-- **The sums of the rule on panel `21`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 21` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP21 : ∀ g < 5, (oballPanelSumsP21 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 21 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 21 g fun i hi ↦ (oballPanelChecksP21 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP21G0, oballPanelSumEqP21G1, oballPanelSumEqP21G2,
    oballPanelSumEqP21G3, oballPanelSumEqP21G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
