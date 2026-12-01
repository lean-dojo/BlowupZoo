/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P15Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P15Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P15Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P15Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P15Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P15Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P15Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P15Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `15`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `15` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP15` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP15` (one example): `NodeChecks 15 i (oballPanelOutP15 i)` for `i < 32`.
* `oballPanelSumP15G<g>`, `oballPanelSumEqP15G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP15`, `oballPanelPairSumP15` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 15` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 15` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP15N<i>G<g>`,
`oballOutputP15N<i>` of the node modules `P15Q0.lean` to `P15Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `15`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP15 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP15N0, oballOutP15N1, oballOutP15N2, oballOutP15N3, oballOutP15N4,
    oballOutP15N5, oballOutP15N6, oballOutP15N7, oballOutP15N8, oballOutP15N9,
    oballOutP15N10, oballOutP15N11, oballOutP15N12, oballOutP15N13, oballOutP15N14,
    oballOutP15N15, oballOutP15N16, oballOutP15N17, oballOutP15N18, oballOutP15N19,
    oballOutP15N20, oballOutP15N21, oballOutP15N22, oballOutP15N23, oballOutP15N24,
    oballOutP15N25, oballOutP15N26, oballOutP15N27, oballOutP15N28, oballOutP15N29,
    oballOutP15N30, oballOutP15N31] i 0

/-- **Every node of panel `15` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP15 : ∀ i < 32, NodeChecks 15 i (oballPanelOutP15 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 15) rfl oballGroupP15N0G0 oballGroupP15N0G1 oballGroupP15N0G2
      oballGroupP15N0G3 oballGroupP15N0G4 oballOutputP15N0,
    nodeChecks_of_five (s := nodeShift 15) rfl oballGroupP15N1G0 oballGroupP15N1G1 oballGroupP15N1G2
      oballGroupP15N1G3 oballGroupP15N1G4 oballOutputP15N1,
    nodeChecks_of_five (s := nodeShift 15) rfl oballGroupP15N2G0 oballGroupP15N2G1 oballGroupP15N2G2
      oballGroupP15N2G3 oballGroupP15N2G4 oballOutputP15N2,
    nodeChecks_of_five (s := nodeShift 15) rfl oballGroupP15N3G0 oballGroupP15N3G1 oballGroupP15N3G2
      oballGroupP15N3G3 oballGroupP15N3G4 oballOutputP15N3,
    nodeChecks_of_five (s := nodeShift 15) rfl oballGroupP15N4G0 oballGroupP15N4G1 oballGroupP15N4G2
      oballGroupP15N4G3 oballGroupP15N4G4 oballOutputP15N4,
    nodeChecks_of_five (s := nodeShift 15) rfl oballGroupP15N5G0 oballGroupP15N5G1 oballGroupP15N5G2
      oballGroupP15N5G3 oballGroupP15N5G4 oballOutputP15N5,
    nodeChecks_of_five (s := nodeShift 15) rfl oballGroupP15N6G0 oballGroupP15N6G1 oballGroupP15N6G2
      oballGroupP15N6G3 oballGroupP15N6G4 oballOutputP15N6,
    nodeChecks_of_five (s := nodeShift 15) rfl oballGroupP15N7G0 oballGroupP15N7G1 oballGroupP15N7G2
      oballGroupP15N7G3 oballGroupP15N7G4 oballOutputP15N7,
    nodeChecks_of_five (s := nodeShift 15) rfl oballGroupP15N8G0 oballGroupP15N8G1 oballGroupP15N8G2
      oballGroupP15N8G3 oballGroupP15N8G4 oballOutputP15N8,
    nodeChecks_of_five (s := nodeShift 15) rfl oballGroupP15N9G0 oballGroupP15N9G1 oballGroupP15N9G2
      oballGroupP15N9G3 oballGroupP15N9G4 oballOutputP15N9,
    nodeChecks_of_five (s := nodeShift 15) rfl oballGroupP15N10G0 oballGroupP15N10G1
      oballGroupP15N10G2 oballGroupP15N10G3 oballGroupP15N10G4 oballOutputP15N10,
    nodeChecks_of_five (s := nodeShift 15) rfl oballGroupP15N11G0 oballGroupP15N11G1
      oballGroupP15N11G2 oballGroupP15N11G3 oballGroupP15N11G4 oballOutputP15N11,
    nodeChecks_of_five (s := nodeShift 15) rfl oballGroupP15N12G0 oballGroupP15N12G1
      oballGroupP15N12G2 oballGroupP15N12G3 oballGroupP15N12G4 oballOutputP15N12,
    nodeChecks_of_five (s := nodeShift 15) rfl oballGroupP15N13G0 oballGroupP15N13G1
      oballGroupP15N13G2 oballGroupP15N13G3 oballGroupP15N13G4 oballOutputP15N13,
    nodeChecks_of_five (s := nodeShift 15) rfl oballGroupP15N14G0 oballGroupP15N14G1
      oballGroupP15N14G2 oballGroupP15N14G3 oballGroupP15N14G4 oballOutputP15N14,
    nodeChecks_of_five (s := nodeShift 15) rfl oballGroupP15N15G0 oballGroupP15N15G1
      oballGroupP15N15G2 oballGroupP15N15G3 oballGroupP15N15G4 oballOutputP15N15,
    nodeChecks_of_five (s := nodeShift 15) rfl oballGroupP15N16G0 oballGroupP15N16G1
      oballGroupP15N16G2 oballGroupP15N16G3 oballGroupP15N16G4 oballOutputP15N16,
    nodeChecks_of_five (s := nodeShift 15) rfl oballGroupP15N17G0 oballGroupP15N17G1
      oballGroupP15N17G2 oballGroupP15N17G3 oballGroupP15N17G4 oballOutputP15N17,
    nodeChecks_of_five (s := nodeShift 15) rfl oballGroupP15N18G0 oballGroupP15N18G1
      oballGroupP15N18G2 oballGroupP15N18G3 oballGroupP15N18G4 oballOutputP15N18,
    nodeChecks_of_five (s := nodeShift 15) rfl oballGroupP15N19G0 oballGroupP15N19G1
      oballGroupP15N19G2 oballGroupP15N19G3 oballGroupP15N19G4 oballOutputP15N19,
    nodeChecks_of_five (s := nodeShift 15) rfl oballGroupP15N20G0 oballGroupP15N20G1
      oballGroupP15N20G2 oballGroupP15N20G3 oballGroupP15N20G4 oballOutputP15N20,
    nodeChecks_of_five (s := nodeShift 15) rfl oballGroupP15N21G0 oballGroupP15N21G1
      oballGroupP15N21G2 oballGroupP15N21G3 oballGroupP15N21G4 oballOutputP15N21,
    nodeChecks_of_five (s := nodeShift 15) rfl oballGroupP15N22G0 oballGroupP15N22G1
      oballGroupP15N22G2 oballGroupP15N22G3 oballGroupP15N22G4 oballOutputP15N22,
    nodeChecks_of_five (s := nodeShift 15) rfl oballGroupP15N23G0 oballGroupP15N23G1
      oballGroupP15N23G2 oballGroupP15N23G3 oballGroupP15N23G4 oballOutputP15N23,
    nodeChecks_of_five (s := nodeShift 15) rfl oballGroupP15N24G0 oballGroupP15N24G1
      oballGroupP15N24G2 oballGroupP15N24G3 oballGroupP15N24G4 oballOutputP15N24,
    nodeChecks_of_five (s := nodeShift 15) rfl oballGroupP15N25G0 oballGroupP15N25G1
      oballGroupP15N25G2 oballGroupP15N25G3 oballGroupP15N25G4 oballOutputP15N25,
    nodeChecks_of_five (s := nodeShift 15) rfl oballGroupP15N26G0 oballGroupP15N26G1
      oballGroupP15N26G2 oballGroupP15N26G3 oballGroupP15N26G4 oballOutputP15N26,
    nodeChecks_of_five (s := nodeShift 15) rfl oballGroupP15N27G0 oballGroupP15N27G1
      oballGroupP15N27G2 oballGroupP15N27G3 oballGroupP15N27G4 oballOutputP15N27,
    nodeChecks_of_five (s := nodeShift 15) rfl oballGroupP15N28G0 oballGroupP15N28G1
      oballGroupP15N28G2 oballGroupP15N28G3 oballGroupP15N28G4 oballOutputP15N28,
    nodeChecks_of_five (s := nodeShift 15) rfl oballGroupP15N29G0 oballGroupP15N29G1
      oballGroupP15N29G2 oballGroupP15N29G3 oballGroupP15N29G4 oballOutputP15N29,
    nodeChecks_of_five (s := nodeShift 15) rfl oballGroupP15N30G0 oballGroupP15N30G1
      oballGroupP15N30G2 oballGroupP15N30G3 oballGroupP15N30G4 oballOutputP15N30,
    nodeChecks_of_five (s := nodeShift 15) rfl oballGroupP15N31G0 oballGroupP15N31G1
      oballGroupP15N31G2 oballGroupP15N31G3 oballGroupP15N31G4 oballOutputP15N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `15`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP15G0 : ℕ := kernel_nat% (panelSumNat 15 0 oballPanelOutP15)

/-- The literal of the block `0` of panel `15` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP15G0 :
    (oballPanelSumP15G0 : ℤ) = panelSumInt 15 0 oballPanelOutP15 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `15`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP15G1 : ℕ := kernel_nat% (panelSumNat 15 1 oballPanelOutP15)

/-- The literal of the block `1` of panel `15` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP15G1 :
    (oballPanelSumP15G1 : ℤ) = panelSumInt 15 1 oballPanelOutP15 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `15`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP15G2 : ℕ := kernel_nat% (panelSumNat 15 2 oballPanelOutP15)

/-- The literal of the block `2` of panel `15` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP15G2 :
    (oballPanelSumP15G2 : ℤ) = panelSumInt 15 2 oballPanelOutP15 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `15`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP15G3 : ℕ := kernel_nat% (panelSumNat 15 3 oballPanelOutP15)

/-- The literal of the block `3` of panel `15` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP15G3 :
    (oballPanelSumP15G3 : ℤ) = panelSumInt 15 3 oballPanelOutP15 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `15`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP15G4 : ℕ := kernel_nat% (panelSumNat 15 4 oballPanelOutP15)

/-- The literal of the block `4` of panel `15` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP15G4 :
    (oballPanelSumP15G4 : ℤ) = panelSumInt 15 4 oballPanelOutP15 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `15`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP15 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP15G0, oballPanelSumP15G1, oballPanelSumP15G2, oballPanelSumP15G3,
    oballPanelSumP15G4] g 0

/-- **The sums of the rule on panel `15`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 15` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP15 : ∀ g < 5, (oballPanelSumsP15 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 15 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 15 g fun i hi ↦ (oballPanelChecksP15 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP15G0, oballPanelSumEqP15G1, oballPanelSumEqP15G2,
    oballPanelSumEqP15G3, oballPanelSumEqP15G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
