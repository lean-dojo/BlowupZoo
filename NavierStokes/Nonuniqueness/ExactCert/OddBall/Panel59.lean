/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P59Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P59Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P59Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P59Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P59Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P59Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P59Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P59Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `59`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `59` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP59` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP59` (one example): `NodeChecks 59 i (oballPanelOutP59 i)` for `i < 32`.
* `oballPanelSumP59G<g>`, `oballPanelSumEqP59G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP59`, `oballPanelPairSumP59` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 59` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 59` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP59N<i>G<g>`,
`oballOutputP59N<i>` of the node modules `P59Q0.lean` to `P59Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `59`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP59 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP59N0, oballOutP59N1, oballOutP59N2, oballOutP59N3, oballOutP59N4,
    oballOutP59N5, oballOutP59N6, oballOutP59N7, oballOutP59N8, oballOutP59N9,
    oballOutP59N10, oballOutP59N11, oballOutP59N12, oballOutP59N13, oballOutP59N14,
    oballOutP59N15, oballOutP59N16, oballOutP59N17, oballOutP59N18, oballOutP59N19,
    oballOutP59N20, oballOutP59N21, oballOutP59N22, oballOutP59N23, oballOutP59N24,
    oballOutP59N25, oballOutP59N26, oballOutP59N27, oballOutP59N28, oballOutP59N29,
    oballOutP59N30, oballOutP59N31] i 0

/-- **Every node of panel `59` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP59 : ∀ i < 32, NodeChecks 59 i (oballPanelOutP59 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 59) rfl oballGroupP59N0G0 oballGroupP59N0G1 oballGroupP59N0G2
      oballGroupP59N0G3 oballGroupP59N0G4 oballOutputP59N0,
    nodeChecks_of_five (s := nodeShift 59) rfl oballGroupP59N1G0 oballGroupP59N1G1 oballGroupP59N1G2
      oballGroupP59N1G3 oballGroupP59N1G4 oballOutputP59N1,
    nodeChecks_of_five (s := nodeShift 59) rfl oballGroupP59N2G0 oballGroupP59N2G1 oballGroupP59N2G2
      oballGroupP59N2G3 oballGroupP59N2G4 oballOutputP59N2,
    nodeChecks_of_five (s := nodeShift 59) rfl oballGroupP59N3G0 oballGroupP59N3G1 oballGroupP59N3G2
      oballGroupP59N3G3 oballGroupP59N3G4 oballOutputP59N3,
    nodeChecks_of_five (s := nodeShift 59) rfl oballGroupP59N4G0 oballGroupP59N4G1 oballGroupP59N4G2
      oballGroupP59N4G3 oballGroupP59N4G4 oballOutputP59N4,
    nodeChecks_of_five (s := nodeShift 59) rfl oballGroupP59N5G0 oballGroupP59N5G1 oballGroupP59N5G2
      oballGroupP59N5G3 oballGroupP59N5G4 oballOutputP59N5,
    nodeChecks_of_five (s := nodeShift 59) rfl oballGroupP59N6G0 oballGroupP59N6G1 oballGroupP59N6G2
      oballGroupP59N6G3 oballGroupP59N6G4 oballOutputP59N6,
    nodeChecks_of_five (s := nodeShift 59) rfl oballGroupP59N7G0 oballGroupP59N7G1 oballGroupP59N7G2
      oballGroupP59N7G3 oballGroupP59N7G4 oballOutputP59N7,
    nodeChecks_of_five (s := nodeShift 59) rfl oballGroupP59N8G0 oballGroupP59N8G1 oballGroupP59N8G2
      oballGroupP59N8G3 oballGroupP59N8G4 oballOutputP59N8,
    nodeChecks_of_five (s := nodeShift 59) rfl oballGroupP59N9G0 oballGroupP59N9G1 oballGroupP59N9G2
      oballGroupP59N9G3 oballGroupP59N9G4 oballOutputP59N9,
    nodeChecks_of_five (s := nodeShift 59) rfl oballGroupP59N10G0 oballGroupP59N10G1
      oballGroupP59N10G2 oballGroupP59N10G3 oballGroupP59N10G4 oballOutputP59N10,
    nodeChecks_of_five (s := nodeShift 59) rfl oballGroupP59N11G0 oballGroupP59N11G1
      oballGroupP59N11G2 oballGroupP59N11G3 oballGroupP59N11G4 oballOutputP59N11,
    nodeChecks_of_five (s := nodeShift 59) rfl oballGroupP59N12G0 oballGroupP59N12G1
      oballGroupP59N12G2 oballGroupP59N12G3 oballGroupP59N12G4 oballOutputP59N12,
    nodeChecks_of_five (s := nodeShift 59) rfl oballGroupP59N13G0 oballGroupP59N13G1
      oballGroupP59N13G2 oballGroupP59N13G3 oballGroupP59N13G4 oballOutputP59N13,
    nodeChecks_of_five (s := nodeShift 59) rfl oballGroupP59N14G0 oballGroupP59N14G1
      oballGroupP59N14G2 oballGroupP59N14G3 oballGroupP59N14G4 oballOutputP59N14,
    nodeChecks_of_five (s := nodeShift 59) rfl oballGroupP59N15G0 oballGroupP59N15G1
      oballGroupP59N15G2 oballGroupP59N15G3 oballGroupP59N15G4 oballOutputP59N15,
    nodeChecks_of_five (s := nodeShift 59) rfl oballGroupP59N16G0 oballGroupP59N16G1
      oballGroupP59N16G2 oballGroupP59N16G3 oballGroupP59N16G4 oballOutputP59N16,
    nodeChecks_of_five (s := nodeShift 59) rfl oballGroupP59N17G0 oballGroupP59N17G1
      oballGroupP59N17G2 oballGroupP59N17G3 oballGroupP59N17G4 oballOutputP59N17,
    nodeChecks_of_five (s := nodeShift 59) rfl oballGroupP59N18G0 oballGroupP59N18G1
      oballGroupP59N18G2 oballGroupP59N18G3 oballGroupP59N18G4 oballOutputP59N18,
    nodeChecks_of_five (s := nodeShift 59) rfl oballGroupP59N19G0 oballGroupP59N19G1
      oballGroupP59N19G2 oballGroupP59N19G3 oballGroupP59N19G4 oballOutputP59N19,
    nodeChecks_of_five (s := nodeShift 59) rfl oballGroupP59N20G0 oballGroupP59N20G1
      oballGroupP59N20G2 oballGroupP59N20G3 oballGroupP59N20G4 oballOutputP59N20,
    nodeChecks_of_five (s := nodeShift 59) rfl oballGroupP59N21G0 oballGroupP59N21G1
      oballGroupP59N21G2 oballGroupP59N21G3 oballGroupP59N21G4 oballOutputP59N21,
    nodeChecks_of_five (s := nodeShift 59) rfl oballGroupP59N22G0 oballGroupP59N22G1
      oballGroupP59N22G2 oballGroupP59N22G3 oballGroupP59N22G4 oballOutputP59N22,
    nodeChecks_of_five (s := nodeShift 59) rfl oballGroupP59N23G0 oballGroupP59N23G1
      oballGroupP59N23G2 oballGroupP59N23G3 oballGroupP59N23G4 oballOutputP59N23,
    nodeChecks_of_five (s := nodeShift 59) rfl oballGroupP59N24G0 oballGroupP59N24G1
      oballGroupP59N24G2 oballGroupP59N24G3 oballGroupP59N24G4 oballOutputP59N24,
    nodeChecks_of_five (s := nodeShift 59) rfl oballGroupP59N25G0 oballGroupP59N25G1
      oballGroupP59N25G2 oballGroupP59N25G3 oballGroupP59N25G4 oballOutputP59N25,
    nodeChecks_of_five (s := nodeShift 59) rfl oballGroupP59N26G0 oballGroupP59N26G1
      oballGroupP59N26G2 oballGroupP59N26G3 oballGroupP59N26G4 oballOutputP59N26,
    nodeChecks_of_five (s := nodeShift 59) rfl oballGroupP59N27G0 oballGroupP59N27G1
      oballGroupP59N27G2 oballGroupP59N27G3 oballGroupP59N27G4 oballOutputP59N27,
    nodeChecks_of_five (s := nodeShift 59) rfl oballGroupP59N28G0 oballGroupP59N28G1
      oballGroupP59N28G2 oballGroupP59N28G3 oballGroupP59N28G4 oballOutputP59N28,
    nodeChecks_of_five (s := nodeShift 59) rfl oballGroupP59N29G0 oballGroupP59N29G1
      oballGroupP59N29G2 oballGroupP59N29G3 oballGroupP59N29G4 oballOutputP59N29,
    nodeChecks_of_five (s := nodeShift 59) rfl oballGroupP59N30G0 oballGroupP59N30G1
      oballGroupP59N30G2 oballGroupP59N30G3 oballGroupP59N30G4 oballOutputP59N30,
    nodeChecks_of_five (s := nodeShift 59) rfl oballGroupP59N31G0 oballGroupP59N31G1
      oballGroupP59N31G2 oballGroupP59N31G3 oballGroupP59N31G4 oballOutputP59N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `59`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP59G0 : ℕ := kernel_nat% (panelSumNat 59 0 oballPanelOutP59)

/-- The literal of the block `0` of panel `59` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP59G0 :
    (oballPanelSumP59G0 : ℤ) = panelSumInt 59 0 oballPanelOutP59 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `59`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP59G1 : ℕ := kernel_nat% (panelSumNat 59 1 oballPanelOutP59)

/-- The literal of the block `1` of panel `59` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP59G1 :
    (oballPanelSumP59G1 : ℤ) = panelSumInt 59 1 oballPanelOutP59 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `59`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP59G2 : ℕ := kernel_nat% (panelSumNat 59 2 oballPanelOutP59)

/-- The literal of the block `2` of panel `59` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP59G2 :
    (oballPanelSumP59G2 : ℤ) = panelSumInt 59 2 oballPanelOutP59 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `59`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP59G3 : ℕ := kernel_nat% (panelSumNat 59 3 oballPanelOutP59)

/-- The literal of the block `3` of panel `59` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP59G3 :
    (oballPanelSumP59G3 : ℤ) = panelSumInt 59 3 oballPanelOutP59 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `59`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP59G4 : ℕ := kernel_nat% (panelSumNat 59 4 oballPanelOutP59)

/-- The literal of the block `4` of panel `59` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP59G4 :
    (oballPanelSumP59G4 : ℤ) = panelSumInt 59 4 oballPanelOutP59 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `59`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP59 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP59G0, oballPanelSumP59G1, oballPanelSumP59G2, oballPanelSumP59G3,
    oballPanelSumP59G4] g 0

/-- **The sums of the rule on panel `59`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 59` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP59 : ∀ g < 5, (oballPanelSumsP59 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 59 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 59 g fun i hi ↦ (oballPanelChecksP59 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP59G0, oballPanelSumEqP59G1, oballPanelSumEqP59G2,
    oballPanelSumEqP59G3, oballPanelSumEqP59G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
