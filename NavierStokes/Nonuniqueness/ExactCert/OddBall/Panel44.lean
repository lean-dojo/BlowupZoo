/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P44Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P44Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P44Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P44Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P44Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P44Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P44Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P44Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `44`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `44` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP44` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP44` (one example): `NodeChecks 44 i (oballPanelOutP44 i)` for `i < 32`.
* `oballPanelSumP44G<g>`, `oballPanelSumEqP44G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP44`, `oballPanelPairSumP44` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 44` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 44` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP44N<i>G<g>`,
`oballOutputP44N<i>` of the node modules `P44Q0.lean` to `P44Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `44`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP44 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP44N0, oballOutP44N1, oballOutP44N2, oballOutP44N3, oballOutP44N4,
    oballOutP44N5, oballOutP44N6, oballOutP44N7, oballOutP44N8, oballOutP44N9,
    oballOutP44N10, oballOutP44N11, oballOutP44N12, oballOutP44N13, oballOutP44N14,
    oballOutP44N15, oballOutP44N16, oballOutP44N17, oballOutP44N18, oballOutP44N19,
    oballOutP44N20, oballOutP44N21, oballOutP44N22, oballOutP44N23, oballOutP44N24,
    oballOutP44N25, oballOutP44N26, oballOutP44N27, oballOutP44N28, oballOutP44N29,
    oballOutP44N30, oballOutP44N31] i 0

/-- **Every node of panel `44` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP44 : ∀ i < 32, NodeChecks 44 i (oballPanelOutP44 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 44) rfl oballGroupP44N0G0 oballGroupP44N0G1 oballGroupP44N0G2
      oballGroupP44N0G3 oballGroupP44N0G4 oballOutputP44N0,
    nodeChecks_of_five (s := nodeShift 44) rfl oballGroupP44N1G0 oballGroupP44N1G1 oballGroupP44N1G2
      oballGroupP44N1G3 oballGroupP44N1G4 oballOutputP44N1,
    nodeChecks_of_five (s := nodeShift 44) rfl oballGroupP44N2G0 oballGroupP44N2G1 oballGroupP44N2G2
      oballGroupP44N2G3 oballGroupP44N2G4 oballOutputP44N2,
    nodeChecks_of_five (s := nodeShift 44) rfl oballGroupP44N3G0 oballGroupP44N3G1 oballGroupP44N3G2
      oballGroupP44N3G3 oballGroupP44N3G4 oballOutputP44N3,
    nodeChecks_of_five (s := nodeShift 44) rfl oballGroupP44N4G0 oballGroupP44N4G1 oballGroupP44N4G2
      oballGroupP44N4G3 oballGroupP44N4G4 oballOutputP44N4,
    nodeChecks_of_five (s := nodeShift 44) rfl oballGroupP44N5G0 oballGroupP44N5G1 oballGroupP44N5G2
      oballGroupP44N5G3 oballGroupP44N5G4 oballOutputP44N5,
    nodeChecks_of_five (s := nodeShift 44) rfl oballGroupP44N6G0 oballGroupP44N6G1 oballGroupP44N6G2
      oballGroupP44N6G3 oballGroupP44N6G4 oballOutputP44N6,
    nodeChecks_of_five (s := nodeShift 44) rfl oballGroupP44N7G0 oballGroupP44N7G1 oballGroupP44N7G2
      oballGroupP44N7G3 oballGroupP44N7G4 oballOutputP44N7,
    nodeChecks_of_five (s := nodeShift 44) rfl oballGroupP44N8G0 oballGroupP44N8G1 oballGroupP44N8G2
      oballGroupP44N8G3 oballGroupP44N8G4 oballOutputP44N8,
    nodeChecks_of_five (s := nodeShift 44) rfl oballGroupP44N9G0 oballGroupP44N9G1 oballGroupP44N9G2
      oballGroupP44N9G3 oballGroupP44N9G4 oballOutputP44N9,
    nodeChecks_of_five (s := nodeShift 44) rfl oballGroupP44N10G0 oballGroupP44N10G1
      oballGroupP44N10G2 oballGroupP44N10G3 oballGroupP44N10G4 oballOutputP44N10,
    nodeChecks_of_five (s := nodeShift 44) rfl oballGroupP44N11G0 oballGroupP44N11G1
      oballGroupP44N11G2 oballGroupP44N11G3 oballGroupP44N11G4 oballOutputP44N11,
    nodeChecks_of_five (s := nodeShift 44) rfl oballGroupP44N12G0 oballGroupP44N12G1
      oballGroupP44N12G2 oballGroupP44N12G3 oballGroupP44N12G4 oballOutputP44N12,
    nodeChecks_of_five (s := nodeShift 44) rfl oballGroupP44N13G0 oballGroupP44N13G1
      oballGroupP44N13G2 oballGroupP44N13G3 oballGroupP44N13G4 oballOutputP44N13,
    nodeChecks_of_five (s := nodeShift 44) rfl oballGroupP44N14G0 oballGroupP44N14G1
      oballGroupP44N14G2 oballGroupP44N14G3 oballGroupP44N14G4 oballOutputP44N14,
    nodeChecks_of_five (s := nodeShift 44) rfl oballGroupP44N15G0 oballGroupP44N15G1
      oballGroupP44N15G2 oballGroupP44N15G3 oballGroupP44N15G4 oballOutputP44N15,
    nodeChecks_of_five (s := nodeShift 44) rfl oballGroupP44N16G0 oballGroupP44N16G1
      oballGroupP44N16G2 oballGroupP44N16G3 oballGroupP44N16G4 oballOutputP44N16,
    nodeChecks_of_five (s := nodeShift 44) rfl oballGroupP44N17G0 oballGroupP44N17G1
      oballGroupP44N17G2 oballGroupP44N17G3 oballGroupP44N17G4 oballOutputP44N17,
    nodeChecks_of_five (s := nodeShift 44) rfl oballGroupP44N18G0 oballGroupP44N18G1
      oballGroupP44N18G2 oballGroupP44N18G3 oballGroupP44N18G4 oballOutputP44N18,
    nodeChecks_of_five (s := nodeShift 44) rfl oballGroupP44N19G0 oballGroupP44N19G1
      oballGroupP44N19G2 oballGroupP44N19G3 oballGroupP44N19G4 oballOutputP44N19,
    nodeChecks_of_five (s := nodeShift 44) rfl oballGroupP44N20G0 oballGroupP44N20G1
      oballGroupP44N20G2 oballGroupP44N20G3 oballGroupP44N20G4 oballOutputP44N20,
    nodeChecks_of_five (s := nodeShift 44) rfl oballGroupP44N21G0 oballGroupP44N21G1
      oballGroupP44N21G2 oballGroupP44N21G3 oballGroupP44N21G4 oballOutputP44N21,
    nodeChecks_of_five (s := nodeShift 44) rfl oballGroupP44N22G0 oballGroupP44N22G1
      oballGroupP44N22G2 oballGroupP44N22G3 oballGroupP44N22G4 oballOutputP44N22,
    nodeChecks_of_five (s := nodeShift 44) rfl oballGroupP44N23G0 oballGroupP44N23G1
      oballGroupP44N23G2 oballGroupP44N23G3 oballGroupP44N23G4 oballOutputP44N23,
    nodeChecks_of_five (s := nodeShift 44) rfl oballGroupP44N24G0 oballGroupP44N24G1
      oballGroupP44N24G2 oballGroupP44N24G3 oballGroupP44N24G4 oballOutputP44N24,
    nodeChecks_of_five (s := nodeShift 44) rfl oballGroupP44N25G0 oballGroupP44N25G1
      oballGroupP44N25G2 oballGroupP44N25G3 oballGroupP44N25G4 oballOutputP44N25,
    nodeChecks_of_five (s := nodeShift 44) rfl oballGroupP44N26G0 oballGroupP44N26G1
      oballGroupP44N26G2 oballGroupP44N26G3 oballGroupP44N26G4 oballOutputP44N26,
    nodeChecks_of_five (s := nodeShift 44) rfl oballGroupP44N27G0 oballGroupP44N27G1
      oballGroupP44N27G2 oballGroupP44N27G3 oballGroupP44N27G4 oballOutputP44N27,
    nodeChecks_of_five (s := nodeShift 44) rfl oballGroupP44N28G0 oballGroupP44N28G1
      oballGroupP44N28G2 oballGroupP44N28G3 oballGroupP44N28G4 oballOutputP44N28,
    nodeChecks_of_five (s := nodeShift 44) rfl oballGroupP44N29G0 oballGroupP44N29G1
      oballGroupP44N29G2 oballGroupP44N29G3 oballGroupP44N29G4 oballOutputP44N29,
    nodeChecks_of_five (s := nodeShift 44) rfl oballGroupP44N30G0 oballGroupP44N30G1
      oballGroupP44N30G2 oballGroupP44N30G3 oballGroupP44N30G4 oballOutputP44N30,
    nodeChecks_of_five (s := nodeShift 44) rfl oballGroupP44N31G0 oballGroupP44N31G1
      oballGroupP44N31G2 oballGroupP44N31G3 oballGroupP44N31G4 oballOutputP44N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `44`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP44G0 : ℕ := kernel_nat% (panelSumNat 44 0 oballPanelOutP44)

/-- The literal of the block `0` of panel `44` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP44G0 :
    (oballPanelSumP44G0 : ℤ) = panelSumInt 44 0 oballPanelOutP44 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `44`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP44G1 : ℕ := kernel_nat% (panelSumNat 44 1 oballPanelOutP44)

/-- The literal of the block `1` of panel `44` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP44G1 :
    (oballPanelSumP44G1 : ℤ) = panelSumInt 44 1 oballPanelOutP44 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `44`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP44G2 : ℕ := kernel_nat% (panelSumNat 44 2 oballPanelOutP44)

/-- The literal of the block `2` of panel `44` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP44G2 :
    (oballPanelSumP44G2 : ℤ) = panelSumInt 44 2 oballPanelOutP44 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `44`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP44G3 : ℕ := kernel_nat% (panelSumNat 44 3 oballPanelOutP44)

/-- The literal of the block `3` of panel `44` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP44G3 :
    (oballPanelSumP44G3 : ℤ) = panelSumInt 44 3 oballPanelOutP44 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `44`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP44G4 : ℕ := kernel_nat% (panelSumNat 44 4 oballPanelOutP44)

/-- The literal of the block `4` of panel `44` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP44G4 :
    (oballPanelSumP44G4 : ℤ) = panelSumInt 44 4 oballPanelOutP44 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `44`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP44 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP44G0, oballPanelSumP44G1, oballPanelSumP44G2, oballPanelSumP44G3,
    oballPanelSumP44G4] g 0

/-- **The sums of the rule on panel `44`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 44` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP44 : ∀ g < 5, (oballPanelSumsP44 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 44 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 44 g fun i hi ↦ (oballPanelChecksP44 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP44G0, oballPanelSumEqP44G1, oballPanelSumEqP44G2,
    oballPanelSumEqP44G3, oballPanelSumEqP44G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
