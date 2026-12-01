/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P7Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P7Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P7Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P7Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P7Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P7Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P7Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P7Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `7`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `7` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP7` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP7` (one example): `NodeChecks 7 i (oballPanelOutP7 i)` for `i < 32`.
* `oballPanelSumP7G<g>`, `oballPanelSumEqP7G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP7`, `oballPanelPairSumP7` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 7` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 7` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP7N<i>G<g>`,
`oballOutputP7N<i>` of the node modules `P7Q0.lean` to `P7Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `7`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP7 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP7N0, oballOutP7N1, oballOutP7N2, oballOutP7N3, oballOutP7N4, oballOutP7N5,
    oballOutP7N6, oballOutP7N7, oballOutP7N8, oballOutP7N9, oballOutP7N10, oballOutP7N11,
    oballOutP7N12, oballOutP7N13, oballOutP7N14, oballOutP7N15, oballOutP7N16,
    oballOutP7N17, oballOutP7N18, oballOutP7N19, oballOutP7N20, oballOutP7N21,
    oballOutP7N22, oballOutP7N23, oballOutP7N24, oballOutP7N25, oballOutP7N26,
    oballOutP7N27, oballOutP7N28, oballOutP7N29, oballOutP7N30, oballOutP7N31] i 0

/-- **Every node of panel `7` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP7 : ∀ i < 32, NodeChecks 7 i (oballPanelOutP7 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 7) rfl oballGroupP7N0G0 oballGroupP7N0G1 oballGroupP7N0G2
      oballGroupP7N0G3 oballGroupP7N0G4 oballOutputP7N0,
    nodeChecks_of_five (s := nodeShift 7) rfl oballGroupP7N1G0 oballGroupP7N1G1 oballGroupP7N1G2
      oballGroupP7N1G3 oballGroupP7N1G4 oballOutputP7N1,
    nodeChecks_of_five (s := nodeShift 7) rfl oballGroupP7N2G0 oballGroupP7N2G1 oballGroupP7N2G2
      oballGroupP7N2G3 oballGroupP7N2G4 oballOutputP7N2,
    nodeChecks_of_five (s := nodeShift 7) rfl oballGroupP7N3G0 oballGroupP7N3G1 oballGroupP7N3G2
      oballGroupP7N3G3 oballGroupP7N3G4 oballOutputP7N3,
    nodeChecks_of_five (s := nodeShift 7) rfl oballGroupP7N4G0 oballGroupP7N4G1 oballGroupP7N4G2
      oballGroupP7N4G3 oballGroupP7N4G4 oballOutputP7N4,
    nodeChecks_of_five (s := nodeShift 7) rfl oballGroupP7N5G0 oballGroupP7N5G1 oballGroupP7N5G2
      oballGroupP7N5G3 oballGroupP7N5G4 oballOutputP7N5,
    nodeChecks_of_five (s := nodeShift 7) rfl oballGroupP7N6G0 oballGroupP7N6G1 oballGroupP7N6G2
      oballGroupP7N6G3 oballGroupP7N6G4 oballOutputP7N6,
    nodeChecks_of_five (s := nodeShift 7) rfl oballGroupP7N7G0 oballGroupP7N7G1 oballGroupP7N7G2
      oballGroupP7N7G3 oballGroupP7N7G4 oballOutputP7N7,
    nodeChecks_of_five (s := nodeShift 7) rfl oballGroupP7N8G0 oballGroupP7N8G1 oballGroupP7N8G2
      oballGroupP7N8G3 oballGroupP7N8G4 oballOutputP7N8,
    nodeChecks_of_five (s := nodeShift 7) rfl oballGroupP7N9G0 oballGroupP7N9G1 oballGroupP7N9G2
      oballGroupP7N9G3 oballGroupP7N9G4 oballOutputP7N9,
    nodeChecks_of_five (s := nodeShift 7) rfl oballGroupP7N10G0 oballGroupP7N10G1 oballGroupP7N10G2
      oballGroupP7N10G3 oballGroupP7N10G4 oballOutputP7N10,
    nodeChecks_of_five (s := nodeShift 7) rfl oballGroupP7N11G0 oballGroupP7N11G1 oballGroupP7N11G2
      oballGroupP7N11G3 oballGroupP7N11G4 oballOutputP7N11,
    nodeChecks_of_five (s := nodeShift 7) rfl oballGroupP7N12G0 oballGroupP7N12G1 oballGroupP7N12G2
      oballGroupP7N12G3 oballGroupP7N12G4 oballOutputP7N12,
    nodeChecks_of_five (s := nodeShift 7) rfl oballGroupP7N13G0 oballGroupP7N13G1 oballGroupP7N13G2
      oballGroupP7N13G3 oballGroupP7N13G4 oballOutputP7N13,
    nodeChecks_of_five (s := nodeShift 7) rfl oballGroupP7N14G0 oballGroupP7N14G1 oballGroupP7N14G2
      oballGroupP7N14G3 oballGroupP7N14G4 oballOutputP7N14,
    nodeChecks_of_five (s := nodeShift 7) rfl oballGroupP7N15G0 oballGroupP7N15G1 oballGroupP7N15G2
      oballGroupP7N15G3 oballGroupP7N15G4 oballOutputP7N15,
    nodeChecks_of_five (s := nodeShift 7) rfl oballGroupP7N16G0 oballGroupP7N16G1 oballGroupP7N16G2
      oballGroupP7N16G3 oballGroupP7N16G4 oballOutputP7N16,
    nodeChecks_of_five (s := nodeShift 7) rfl oballGroupP7N17G0 oballGroupP7N17G1 oballGroupP7N17G2
      oballGroupP7N17G3 oballGroupP7N17G4 oballOutputP7N17,
    nodeChecks_of_five (s := nodeShift 7) rfl oballGroupP7N18G0 oballGroupP7N18G1 oballGroupP7N18G2
      oballGroupP7N18G3 oballGroupP7N18G4 oballOutputP7N18,
    nodeChecks_of_five (s := nodeShift 7) rfl oballGroupP7N19G0 oballGroupP7N19G1 oballGroupP7N19G2
      oballGroupP7N19G3 oballGroupP7N19G4 oballOutputP7N19,
    nodeChecks_of_five (s := nodeShift 7) rfl oballGroupP7N20G0 oballGroupP7N20G1 oballGroupP7N20G2
      oballGroupP7N20G3 oballGroupP7N20G4 oballOutputP7N20,
    nodeChecks_of_five (s := nodeShift 7) rfl oballGroupP7N21G0 oballGroupP7N21G1 oballGroupP7N21G2
      oballGroupP7N21G3 oballGroupP7N21G4 oballOutputP7N21,
    nodeChecks_of_five (s := nodeShift 7) rfl oballGroupP7N22G0 oballGroupP7N22G1 oballGroupP7N22G2
      oballGroupP7N22G3 oballGroupP7N22G4 oballOutputP7N22,
    nodeChecks_of_five (s := nodeShift 7) rfl oballGroupP7N23G0 oballGroupP7N23G1 oballGroupP7N23G2
      oballGroupP7N23G3 oballGroupP7N23G4 oballOutputP7N23,
    nodeChecks_of_five (s := nodeShift 7) rfl oballGroupP7N24G0 oballGroupP7N24G1 oballGroupP7N24G2
      oballGroupP7N24G3 oballGroupP7N24G4 oballOutputP7N24,
    nodeChecks_of_five (s := nodeShift 7) rfl oballGroupP7N25G0 oballGroupP7N25G1 oballGroupP7N25G2
      oballGroupP7N25G3 oballGroupP7N25G4 oballOutputP7N25,
    nodeChecks_of_five (s := nodeShift 7) rfl oballGroupP7N26G0 oballGroupP7N26G1 oballGroupP7N26G2
      oballGroupP7N26G3 oballGroupP7N26G4 oballOutputP7N26,
    nodeChecks_of_five (s := nodeShift 7) rfl oballGroupP7N27G0 oballGroupP7N27G1 oballGroupP7N27G2
      oballGroupP7N27G3 oballGroupP7N27G4 oballOutputP7N27,
    nodeChecks_of_five (s := nodeShift 7) rfl oballGroupP7N28G0 oballGroupP7N28G1 oballGroupP7N28G2
      oballGroupP7N28G3 oballGroupP7N28G4 oballOutputP7N28,
    nodeChecks_of_five (s := nodeShift 7) rfl oballGroupP7N29G0 oballGroupP7N29G1 oballGroupP7N29G2
      oballGroupP7N29G3 oballGroupP7N29G4 oballOutputP7N29,
    nodeChecks_of_five (s := nodeShift 7) rfl oballGroupP7N30G0 oballGroupP7N30G1 oballGroupP7N30G2
      oballGroupP7N30G3 oballGroupP7N30G4 oballOutputP7N30,
    nodeChecks_of_five (s := nodeShift 7) rfl oballGroupP7N31G0 oballGroupP7N31G1 oballGroupP7N31G2
      oballGroupP7N31G3 oballGroupP7N31G4 oballOutputP7N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `7`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP7G0 : ℕ := kernel_nat% (panelSumNat 7 0 oballPanelOutP7)

/-- The literal of the block `0` of panel `7` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP7G0 :
    (oballPanelSumP7G0 : ℤ) = panelSumInt 7 0 oballPanelOutP7 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `7`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP7G1 : ℕ := kernel_nat% (panelSumNat 7 1 oballPanelOutP7)

/-- The literal of the block `1` of panel `7` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP7G1 :
    (oballPanelSumP7G1 : ℤ) = panelSumInt 7 1 oballPanelOutP7 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `7`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP7G2 : ℕ := kernel_nat% (panelSumNat 7 2 oballPanelOutP7)

/-- The literal of the block `2` of panel `7` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP7G2 :
    (oballPanelSumP7G2 : ℤ) = panelSumInt 7 2 oballPanelOutP7 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `7`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP7G3 : ℕ := kernel_nat% (panelSumNat 7 3 oballPanelOutP7)

/-- The literal of the block `3` of panel `7` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP7G3 :
    (oballPanelSumP7G3 : ℤ) = panelSumInt 7 3 oballPanelOutP7 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `7`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP7G4 : ℕ := kernel_nat% (panelSumNat 7 4 oballPanelOutP7)

/-- The literal of the block `4` of panel `7` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP7G4 :
    (oballPanelSumP7G4 : ℤ) = panelSumInt 7 4 oballPanelOutP7 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `7`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP7 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP7G0, oballPanelSumP7G1, oballPanelSumP7G2, oballPanelSumP7G3,
    oballPanelSumP7G4] g 0

/-- **The sums of the rule on panel `7`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 7` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP7 : ∀ g < 5, (oballPanelSumsP7 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 7 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 7 g fun i hi ↦ (oballPanelChecksP7 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP7G0, oballPanelSumEqP7G1, oballPanelSumEqP7G2, oballPanelSumEqP7G3,
    oballPanelSumEqP7G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
