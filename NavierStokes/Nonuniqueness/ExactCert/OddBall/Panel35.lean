/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P35Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P35Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P35Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P35Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P35Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P35Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P35Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P35Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `35`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `35` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP35` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP35` (one example): `NodeChecks 35 i (oballPanelOutP35 i)` for `i < 32`.
* `oballPanelSumP35G<g>`, `oballPanelSumEqP35G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP35`, `oballPanelPairSumP35` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 35` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 35` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP35N<i>G<g>`,
`oballOutputP35N<i>` of the node modules `P35Q0.lean` to `P35Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `35`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP35 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP35N0, oballOutP35N1, oballOutP35N2, oballOutP35N3, oballOutP35N4,
    oballOutP35N5, oballOutP35N6, oballOutP35N7, oballOutP35N8, oballOutP35N9,
    oballOutP35N10, oballOutP35N11, oballOutP35N12, oballOutP35N13, oballOutP35N14,
    oballOutP35N15, oballOutP35N16, oballOutP35N17, oballOutP35N18, oballOutP35N19,
    oballOutP35N20, oballOutP35N21, oballOutP35N22, oballOutP35N23, oballOutP35N24,
    oballOutP35N25, oballOutP35N26, oballOutP35N27, oballOutP35N28, oballOutP35N29,
    oballOutP35N30, oballOutP35N31] i 0

/-- **Every node of panel `35` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP35 : ∀ i < 32, NodeChecks 35 i (oballPanelOutP35 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 35) rfl oballGroupP35N0G0 oballGroupP35N0G1 oballGroupP35N0G2
      oballGroupP35N0G3 oballGroupP35N0G4 oballOutputP35N0,
    nodeChecks_of_five (s := nodeShift 35) rfl oballGroupP35N1G0 oballGroupP35N1G1 oballGroupP35N1G2
      oballGroupP35N1G3 oballGroupP35N1G4 oballOutputP35N1,
    nodeChecks_of_five (s := nodeShift 35) rfl oballGroupP35N2G0 oballGroupP35N2G1 oballGroupP35N2G2
      oballGroupP35N2G3 oballGroupP35N2G4 oballOutputP35N2,
    nodeChecks_of_five (s := nodeShift 35) rfl oballGroupP35N3G0 oballGroupP35N3G1 oballGroupP35N3G2
      oballGroupP35N3G3 oballGroupP35N3G4 oballOutputP35N3,
    nodeChecks_of_five (s := nodeShift 35) rfl oballGroupP35N4G0 oballGroupP35N4G1 oballGroupP35N4G2
      oballGroupP35N4G3 oballGroupP35N4G4 oballOutputP35N4,
    nodeChecks_of_five (s := nodeShift 35) rfl oballGroupP35N5G0 oballGroupP35N5G1 oballGroupP35N5G2
      oballGroupP35N5G3 oballGroupP35N5G4 oballOutputP35N5,
    nodeChecks_of_five (s := nodeShift 35) rfl oballGroupP35N6G0 oballGroupP35N6G1 oballGroupP35N6G2
      oballGroupP35N6G3 oballGroupP35N6G4 oballOutputP35N6,
    nodeChecks_of_five (s := nodeShift 35) rfl oballGroupP35N7G0 oballGroupP35N7G1 oballGroupP35N7G2
      oballGroupP35N7G3 oballGroupP35N7G4 oballOutputP35N7,
    nodeChecks_of_five (s := nodeShift 35) rfl oballGroupP35N8G0 oballGroupP35N8G1 oballGroupP35N8G2
      oballGroupP35N8G3 oballGroupP35N8G4 oballOutputP35N8,
    nodeChecks_of_five (s := nodeShift 35) rfl oballGroupP35N9G0 oballGroupP35N9G1 oballGroupP35N9G2
      oballGroupP35N9G3 oballGroupP35N9G4 oballOutputP35N9,
    nodeChecks_of_five (s := nodeShift 35) rfl oballGroupP35N10G0 oballGroupP35N10G1
      oballGroupP35N10G2 oballGroupP35N10G3 oballGroupP35N10G4 oballOutputP35N10,
    nodeChecks_of_five (s := nodeShift 35) rfl oballGroupP35N11G0 oballGroupP35N11G1
      oballGroupP35N11G2 oballGroupP35N11G3 oballGroupP35N11G4 oballOutputP35N11,
    nodeChecks_of_five (s := nodeShift 35) rfl oballGroupP35N12G0 oballGroupP35N12G1
      oballGroupP35N12G2 oballGroupP35N12G3 oballGroupP35N12G4 oballOutputP35N12,
    nodeChecks_of_five (s := nodeShift 35) rfl oballGroupP35N13G0 oballGroupP35N13G1
      oballGroupP35N13G2 oballGroupP35N13G3 oballGroupP35N13G4 oballOutputP35N13,
    nodeChecks_of_five (s := nodeShift 35) rfl oballGroupP35N14G0 oballGroupP35N14G1
      oballGroupP35N14G2 oballGroupP35N14G3 oballGroupP35N14G4 oballOutputP35N14,
    nodeChecks_of_five (s := nodeShift 35) rfl oballGroupP35N15G0 oballGroupP35N15G1
      oballGroupP35N15G2 oballGroupP35N15G3 oballGroupP35N15G4 oballOutputP35N15,
    nodeChecks_of_five (s := nodeShift 35) rfl oballGroupP35N16G0 oballGroupP35N16G1
      oballGroupP35N16G2 oballGroupP35N16G3 oballGroupP35N16G4 oballOutputP35N16,
    nodeChecks_of_five (s := nodeShift 35) rfl oballGroupP35N17G0 oballGroupP35N17G1
      oballGroupP35N17G2 oballGroupP35N17G3 oballGroupP35N17G4 oballOutputP35N17,
    nodeChecks_of_five (s := nodeShift 35) rfl oballGroupP35N18G0 oballGroupP35N18G1
      oballGroupP35N18G2 oballGroupP35N18G3 oballGroupP35N18G4 oballOutputP35N18,
    nodeChecks_of_five (s := nodeShift 35) rfl oballGroupP35N19G0 oballGroupP35N19G1
      oballGroupP35N19G2 oballGroupP35N19G3 oballGroupP35N19G4 oballOutputP35N19,
    nodeChecks_of_five (s := nodeShift 35) rfl oballGroupP35N20G0 oballGroupP35N20G1
      oballGroupP35N20G2 oballGroupP35N20G3 oballGroupP35N20G4 oballOutputP35N20,
    nodeChecks_of_five (s := nodeShift 35) rfl oballGroupP35N21G0 oballGroupP35N21G1
      oballGroupP35N21G2 oballGroupP35N21G3 oballGroupP35N21G4 oballOutputP35N21,
    nodeChecks_of_five (s := nodeShift 35) rfl oballGroupP35N22G0 oballGroupP35N22G1
      oballGroupP35N22G2 oballGroupP35N22G3 oballGroupP35N22G4 oballOutputP35N22,
    nodeChecks_of_five (s := nodeShift 35) rfl oballGroupP35N23G0 oballGroupP35N23G1
      oballGroupP35N23G2 oballGroupP35N23G3 oballGroupP35N23G4 oballOutputP35N23,
    nodeChecks_of_five (s := nodeShift 35) rfl oballGroupP35N24G0 oballGroupP35N24G1
      oballGroupP35N24G2 oballGroupP35N24G3 oballGroupP35N24G4 oballOutputP35N24,
    nodeChecks_of_five (s := nodeShift 35) rfl oballGroupP35N25G0 oballGroupP35N25G1
      oballGroupP35N25G2 oballGroupP35N25G3 oballGroupP35N25G4 oballOutputP35N25,
    nodeChecks_of_five (s := nodeShift 35) rfl oballGroupP35N26G0 oballGroupP35N26G1
      oballGroupP35N26G2 oballGroupP35N26G3 oballGroupP35N26G4 oballOutputP35N26,
    nodeChecks_of_five (s := nodeShift 35) rfl oballGroupP35N27G0 oballGroupP35N27G1
      oballGroupP35N27G2 oballGroupP35N27G3 oballGroupP35N27G4 oballOutputP35N27,
    nodeChecks_of_five (s := nodeShift 35) rfl oballGroupP35N28G0 oballGroupP35N28G1
      oballGroupP35N28G2 oballGroupP35N28G3 oballGroupP35N28G4 oballOutputP35N28,
    nodeChecks_of_five (s := nodeShift 35) rfl oballGroupP35N29G0 oballGroupP35N29G1
      oballGroupP35N29G2 oballGroupP35N29G3 oballGroupP35N29G4 oballOutputP35N29,
    nodeChecks_of_five (s := nodeShift 35) rfl oballGroupP35N30G0 oballGroupP35N30G1
      oballGroupP35N30G2 oballGroupP35N30G3 oballGroupP35N30G4 oballOutputP35N30,
    nodeChecks_of_five (s := nodeShift 35) rfl oballGroupP35N31G0 oballGroupP35N31G1
      oballGroupP35N31G2 oballGroupP35N31G3 oballGroupP35N31G4 oballOutputP35N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `35`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP35G0 : ℕ := kernel_nat% (panelSumNat 35 0 oballPanelOutP35)

/-- The literal of the block `0` of panel `35` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP35G0 :
    (oballPanelSumP35G0 : ℤ) = panelSumInt 35 0 oballPanelOutP35 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `35`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP35G1 : ℕ := kernel_nat% (panelSumNat 35 1 oballPanelOutP35)

/-- The literal of the block `1` of panel `35` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP35G1 :
    (oballPanelSumP35G1 : ℤ) = panelSumInt 35 1 oballPanelOutP35 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `35`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP35G2 : ℕ := kernel_nat% (panelSumNat 35 2 oballPanelOutP35)

/-- The literal of the block `2` of panel `35` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP35G2 :
    (oballPanelSumP35G2 : ℤ) = panelSumInt 35 2 oballPanelOutP35 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `35`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP35G3 : ℕ := kernel_nat% (panelSumNat 35 3 oballPanelOutP35)

/-- The literal of the block `3` of panel `35` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP35G3 :
    (oballPanelSumP35G3 : ℤ) = panelSumInt 35 3 oballPanelOutP35 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `35`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP35G4 : ℕ := kernel_nat% (panelSumNat 35 4 oballPanelOutP35)

/-- The literal of the block `4` of panel `35` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP35G4 :
    (oballPanelSumP35G4 : ℤ) = panelSumInt 35 4 oballPanelOutP35 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `35`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP35 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP35G0, oballPanelSumP35G1, oballPanelSumP35G2, oballPanelSumP35G3,
    oballPanelSumP35G4] g 0

/-- **The sums of the rule on panel `35`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 35` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP35 : ∀ g < 5, (oballPanelSumsP35 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 35 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 35 g fun i hi ↦ (oballPanelChecksP35 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP35G0, oballPanelSumEqP35G1, oballPanelSumEqP35G2,
    oballPanelSumEqP35G3, oballPanelSumEqP35G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
