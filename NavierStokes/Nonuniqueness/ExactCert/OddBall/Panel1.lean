/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P1Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P1Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P1Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P1Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P1Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P1Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P1Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P1Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `1`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `1` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP1` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP1` (one example): `NodeChecks 1 i (oballPanelOutP1 i)` for `i < 32`.
* `oballPanelSumP1G<g>`, `oballPanelSumEqP1G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP1`, `oballPanelPairSumP1` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 1` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 1` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP1N<i>G<g>`,
`oballOutputP1N<i>` of the node modules `P1Q0.lean` to `P1Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `1`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP1 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP1N0, oballOutP1N1, oballOutP1N2, oballOutP1N3, oballOutP1N4, oballOutP1N5,
    oballOutP1N6, oballOutP1N7, oballOutP1N8, oballOutP1N9, oballOutP1N10, oballOutP1N11,
    oballOutP1N12, oballOutP1N13, oballOutP1N14, oballOutP1N15, oballOutP1N16,
    oballOutP1N17, oballOutP1N18, oballOutP1N19, oballOutP1N20, oballOutP1N21,
    oballOutP1N22, oballOutP1N23, oballOutP1N24, oballOutP1N25, oballOutP1N26,
    oballOutP1N27, oballOutP1N28, oballOutP1N29, oballOutP1N30, oballOutP1N31] i 0

/-- **Every node of panel `1` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP1 : ∀ i < 32, NodeChecks 1 i (oballPanelOutP1 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 1) rfl oballGroupP1N0G0 oballGroupP1N0G1 oballGroupP1N0G2
      oballGroupP1N0G3 oballGroupP1N0G4 oballOutputP1N0,
    nodeChecks_of_five (s := nodeShift 1) rfl oballGroupP1N1G0 oballGroupP1N1G1 oballGroupP1N1G2
      oballGroupP1N1G3 oballGroupP1N1G4 oballOutputP1N1,
    nodeChecks_of_five (s := nodeShift 1) rfl oballGroupP1N2G0 oballGroupP1N2G1 oballGroupP1N2G2
      oballGroupP1N2G3 oballGroupP1N2G4 oballOutputP1N2,
    nodeChecks_of_five (s := nodeShift 1) rfl oballGroupP1N3G0 oballGroupP1N3G1 oballGroupP1N3G2
      oballGroupP1N3G3 oballGroupP1N3G4 oballOutputP1N3,
    nodeChecks_of_five (s := nodeShift 1) rfl oballGroupP1N4G0 oballGroupP1N4G1 oballGroupP1N4G2
      oballGroupP1N4G3 oballGroupP1N4G4 oballOutputP1N4,
    nodeChecks_of_five (s := nodeShift 1) rfl oballGroupP1N5G0 oballGroupP1N5G1 oballGroupP1N5G2
      oballGroupP1N5G3 oballGroupP1N5G4 oballOutputP1N5,
    nodeChecks_of_five (s := nodeShift 1) rfl oballGroupP1N6G0 oballGroupP1N6G1 oballGroupP1N6G2
      oballGroupP1N6G3 oballGroupP1N6G4 oballOutputP1N6,
    nodeChecks_of_five (s := nodeShift 1) rfl oballGroupP1N7G0 oballGroupP1N7G1 oballGroupP1N7G2
      oballGroupP1N7G3 oballGroupP1N7G4 oballOutputP1N7,
    nodeChecks_of_five (s := nodeShift 1) rfl oballGroupP1N8G0 oballGroupP1N8G1 oballGroupP1N8G2
      oballGroupP1N8G3 oballGroupP1N8G4 oballOutputP1N8,
    nodeChecks_of_five (s := nodeShift 1) rfl oballGroupP1N9G0 oballGroupP1N9G1 oballGroupP1N9G2
      oballGroupP1N9G3 oballGroupP1N9G4 oballOutputP1N9,
    nodeChecks_of_five (s := nodeShift 1) rfl oballGroupP1N10G0 oballGroupP1N10G1 oballGroupP1N10G2
      oballGroupP1N10G3 oballGroupP1N10G4 oballOutputP1N10,
    nodeChecks_of_five (s := nodeShift 1) rfl oballGroupP1N11G0 oballGroupP1N11G1 oballGroupP1N11G2
      oballGroupP1N11G3 oballGroupP1N11G4 oballOutputP1N11,
    nodeChecks_of_five (s := nodeShift 1) rfl oballGroupP1N12G0 oballGroupP1N12G1 oballGroupP1N12G2
      oballGroupP1N12G3 oballGroupP1N12G4 oballOutputP1N12,
    nodeChecks_of_five (s := nodeShift 1) rfl oballGroupP1N13G0 oballGroupP1N13G1 oballGroupP1N13G2
      oballGroupP1N13G3 oballGroupP1N13G4 oballOutputP1N13,
    nodeChecks_of_five (s := nodeShift 1) rfl oballGroupP1N14G0 oballGroupP1N14G1 oballGroupP1N14G2
      oballGroupP1N14G3 oballGroupP1N14G4 oballOutputP1N14,
    nodeChecks_of_five (s := nodeShift 1) rfl oballGroupP1N15G0 oballGroupP1N15G1 oballGroupP1N15G2
      oballGroupP1N15G3 oballGroupP1N15G4 oballOutputP1N15,
    nodeChecks_of_five (s := nodeShift 1) rfl oballGroupP1N16G0 oballGroupP1N16G1 oballGroupP1N16G2
      oballGroupP1N16G3 oballGroupP1N16G4 oballOutputP1N16,
    nodeChecks_of_five (s := nodeShift 1) rfl oballGroupP1N17G0 oballGroupP1N17G1 oballGroupP1N17G2
      oballGroupP1N17G3 oballGroupP1N17G4 oballOutputP1N17,
    nodeChecks_of_five (s := nodeShift 1) rfl oballGroupP1N18G0 oballGroupP1N18G1 oballGroupP1N18G2
      oballGroupP1N18G3 oballGroupP1N18G4 oballOutputP1N18,
    nodeChecks_of_five (s := nodeShift 1) rfl oballGroupP1N19G0 oballGroupP1N19G1 oballGroupP1N19G2
      oballGroupP1N19G3 oballGroupP1N19G4 oballOutputP1N19,
    nodeChecks_of_five (s := nodeShift 1) rfl oballGroupP1N20G0 oballGroupP1N20G1 oballGroupP1N20G2
      oballGroupP1N20G3 oballGroupP1N20G4 oballOutputP1N20,
    nodeChecks_of_five (s := nodeShift 1) rfl oballGroupP1N21G0 oballGroupP1N21G1 oballGroupP1N21G2
      oballGroupP1N21G3 oballGroupP1N21G4 oballOutputP1N21,
    nodeChecks_of_five (s := nodeShift 1) rfl oballGroupP1N22G0 oballGroupP1N22G1 oballGroupP1N22G2
      oballGroupP1N22G3 oballGroupP1N22G4 oballOutputP1N22,
    nodeChecks_of_five (s := nodeShift 1) rfl oballGroupP1N23G0 oballGroupP1N23G1 oballGroupP1N23G2
      oballGroupP1N23G3 oballGroupP1N23G4 oballOutputP1N23,
    nodeChecks_of_five (s := nodeShift 1) rfl oballGroupP1N24G0 oballGroupP1N24G1 oballGroupP1N24G2
      oballGroupP1N24G3 oballGroupP1N24G4 oballOutputP1N24,
    nodeChecks_of_five (s := nodeShift 1) rfl oballGroupP1N25G0 oballGroupP1N25G1 oballGroupP1N25G2
      oballGroupP1N25G3 oballGroupP1N25G4 oballOutputP1N25,
    nodeChecks_of_five (s := nodeShift 1) rfl oballGroupP1N26G0 oballGroupP1N26G1 oballGroupP1N26G2
      oballGroupP1N26G3 oballGroupP1N26G4 oballOutputP1N26,
    nodeChecks_of_five (s := nodeShift 1) rfl oballGroupP1N27G0 oballGroupP1N27G1 oballGroupP1N27G2
      oballGroupP1N27G3 oballGroupP1N27G4 oballOutputP1N27,
    nodeChecks_of_five (s := nodeShift 1) rfl oballGroupP1N28G0 oballGroupP1N28G1 oballGroupP1N28G2
      oballGroupP1N28G3 oballGroupP1N28G4 oballOutputP1N28,
    nodeChecks_of_five (s := nodeShift 1) rfl oballGroupP1N29G0 oballGroupP1N29G1 oballGroupP1N29G2
      oballGroupP1N29G3 oballGroupP1N29G4 oballOutputP1N29,
    nodeChecks_of_five (s := nodeShift 1) rfl oballGroupP1N30G0 oballGroupP1N30G1 oballGroupP1N30G2
      oballGroupP1N30G3 oballGroupP1N30G4 oballOutputP1N30,
    nodeChecks_of_five (s := nodeShift 1) rfl oballGroupP1N31G0 oballGroupP1N31G1 oballGroupP1N31G2
      oballGroupP1N31G3 oballGroupP1N31G4 oballOutputP1N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `1`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP1G0 : ℕ := kernel_nat% (panelSumNat 1 0 oballPanelOutP1)

/-- The literal of the block `0` of panel `1` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP1G0 :
    (oballPanelSumP1G0 : ℤ) = panelSumInt 1 0 oballPanelOutP1 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `1`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP1G1 : ℕ := kernel_nat% (panelSumNat 1 1 oballPanelOutP1)

/-- The literal of the block `1` of panel `1` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP1G1 :
    (oballPanelSumP1G1 : ℤ) = panelSumInt 1 1 oballPanelOutP1 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `1`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP1G2 : ℕ := kernel_nat% (panelSumNat 1 2 oballPanelOutP1)

/-- The literal of the block `2` of panel `1` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP1G2 :
    (oballPanelSumP1G2 : ℤ) = panelSumInt 1 2 oballPanelOutP1 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `1`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP1G3 : ℕ := kernel_nat% (panelSumNat 1 3 oballPanelOutP1)

/-- The literal of the block `3` of panel `1` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP1G3 :
    (oballPanelSumP1G3 : ℤ) = panelSumInt 1 3 oballPanelOutP1 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `1`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP1G4 : ℕ := kernel_nat% (panelSumNat 1 4 oballPanelOutP1)

/-- The literal of the block `4` of panel `1` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP1G4 :
    (oballPanelSumP1G4 : ℤ) = panelSumInt 1 4 oballPanelOutP1 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `1`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP1 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP1G0, oballPanelSumP1G1, oballPanelSumP1G2, oballPanelSumP1G3,
    oballPanelSumP1G4] g 0

/-- **The sums of the rule on panel `1`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 1` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP1 : ∀ g < 5, (oballPanelSumsP1 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 1 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 1 g fun i hi ↦ (oballPanelChecksP1 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP1G0, oballPanelSumEqP1G1, oballPanelSumEqP1G2, oballPanelSumEqP1G3,
    oballPanelSumEqP1G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
