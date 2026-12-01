/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P31Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P31Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P31Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P31Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P31Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P31Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P31Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P31Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `31`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `31` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP31` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP31` (one example): `NodeChecks 31 i (oballPanelOutP31 i)` for `i < 32`.
* `oballPanelSumP31G<g>`, `oballPanelSumEqP31G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP31`, `oballPanelPairSumP31` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 31` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 31` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP31N<i>G<g>`,
`oballOutputP31N<i>` of the node modules `P31Q0.lean` to `P31Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `31`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP31 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP31N0, oballOutP31N1, oballOutP31N2, oballOutP31N3, oballOutP31N4,
    oballOutP31N5, oballOutP31N6, oballOutP31N7, oballOutP31N8, oballOutP31N9,
    oballOutP31N10, oballOutP31N11, oballOutP31N12, oballOutP31N13, oballOutP31N14,
    oballOutP31N15, oballOutP31N16, oballOutP31N17, oballOutP31N18, oballOutP31N19,
    oballOutP31N20, oballOutP31N21, oballOutP31N22, oballOutP31N23, oballOutP31N24,
    oballOutP31N25, oballOutP31N26, oballOutP31N27, oballOutP31N28, oballOutP31N29,
    oballOutP31N30, oballOutP31N31] i 0

/-- **Every node of panel `31` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP31 : ∀ i < 32, NodeChecks 31 i (oballPanelOutP31 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 31) rfl oballGroupP31N0G0 oballGroupP31N0G1 oballGroupP31N0G2
      oballGroupP31N0G3 oballGroupP31N0G4 oballOutputP31N0,
    nodeChecks_of_five (s := nodeShift 31) rfl oballGroupP31N1G0 oballGroupP31N1G1 oballGroupP31N1G2
      oballGroupP31N1G3 oballGroupP31N1G4 oballOutputP31N1,
    nodeChecks_of_five (s := nodeShift 31) rfl oballGroupP31N2G0 oballGroupP31N2G1 oballGroupP31N2G2
      oballGroupP31N2G3 oballGroupP31N2G4 oballOutputP31N2,
    nodeChecks_of_five (s := nodeShift 31) rfl oballGroupP31N3G0 oballGroupP31N3G1 oballGroupP31N3G2
      oballGroupP31N3G3 oballGroupP31N3G4 oballOutputP31N3,
    nodeChecks_of_five (s := nodeShift 31) rfl oballGroupP31N4G0 oballGroupP31N4G1 oballGroupP31N4G2
      oballGroupP31N4G3 oballGroupP31N4G4 oballOutputP31N4,
    nodeChecks_of_five (s := nodeShift 31) rfl oballGroupP31N5G0 oballGroupP31N5G1 oballGroupP31N5G2
      oballGroupP31N5G3 oballGroupP31N5G4 oballOutputP31N5,
    nodeChecks_of_five (s := nodeShift 31) rfl oballGroupP31N6G0 oballGroupP31N6G1 oballGroupP31N6G2
      oballGroupP31N6G3 oballGroupP31N6G4 oballOutputP31N6,
    nodeChecks_of_five (s := nodeShift 31) rfl oballGroupP31N7G0 oballGroupP31N7G1 oballGroupP31N7G2
      oballGroupP31N7G3 oballGroupP31N7G4 oballOutputP31N7,
    nodeChecks_of_five (s := nodeShift 31) rfl oballGroupP31N8G0 oballGroupP31N8G1 oballGroupP31N8G2
      oballGroupP31N8G3 oballGroupP31N8G4 oballOutputP31N8,
    nodeChecks_of_five (s := nodeShift 31) rfl oballGroupP31N9G0 oballGroupP31N9G1 oballGroupP31N9G2
      oballGroupP31N9G3 oballGroupP31N9G4 oballOutputP31N9,
    nodeChecks_of_five (s := nodeShift 31) rfl oballGroupP31N10G0 oballGroupP31N10G1
      oballGroupP31N10G2 oballGroupP31N10G3 oballGroupP31N10G4 oballOutputP31N10,
    nodeChecks_of_five (s := nodeShift 31) rfl oballGroupP31N11G0 oballGroupP31N11G1
      oballGroupP31N11G2 oballGroupP31N11G3 oballGroupP31N11G4 oballOutputP31N11,
    nodeChecks_of_five (s := nodeShift 31) rfl oballGroupP31N12G0 oballGroupP31N12G1
      oballGroupP31N12G2 oballGroupP31N12G3 oballGroupP31N12G4 oballOutputP31N12,
    nodeChecks_of_five (s := nodeShift 31) rfl oballGroupP31N13G0 oballGroupP31N13G1
      oballGroupP31N13G2 oballGroupP31N13G3 oballGroupP31N13G4 oballOutputP31N13,
    nodeChecks_of_five (s := nodeShift 31) rfl oballGroupP31N14G0 oballGroupP31N14G1
      oballGroupP31N14G2 oballGroupP31N14G3 oballGroupP31N14G4 oballOutputP31N14,
    nodeChecks_of_five (s := nodeShift 31) rfl oballGroupP31N15G0 oballGroupP31N15G1
      oballGroupP31N15G2 oballGroupP31N15G3 oballGroupP31N15G4 oballOutputP31N15,
    nodeChecks_of_five (s := nodeShift 31) rfl oballGroupP31N16G0 oballGroupP31N16G1
      oballGroupP31N16G2 oballGroupP31N16G3 oballGroupP31N16G4 oballOutputP31N16,
    nodeChecks_of_five (s := nodeShift 31) rfl oballGroupP31N17G0 oballGroupP31N17G1
      oballGroupP31N17G2 oballGroupP31N17G3 oballGroupP31N17G4 oballOutputP31N17,
    nodeChecks_of_five (s := nodeShift 31) rfl oballGroupP31N18G0 oballGroupP31N18G1
      oballGroupP31N18G2 oballGroupP31N18G3 oballGroupP31N18G4 oballOutputP31N18,
    nodeChecks_of_five (s := nodeShift 31) rfl oballGroupP31N19G0 oballGroupP31N19G1
      oballGroupP31N19G2 oballGroupP31N19G3 oballGroupP31N19G4 oballOutputP31N19,
    nodeChecks_of_five (s := nodeShift 31) rfl oballGroupP31N20G0 oballGroupP31N20G1
      oballGroupP31N20G2 oballGroupP31N20G3 oballGroupP31N20G4 oballOutputP31N20,
    nodeChecks_of_five (s := nodeShift 31) rfl oballGroupP31N21G0 oballGroupP31N21G1
      oballGroupP31N21G2 oballGroupP31N21G3 oballGroupP31N21G4 oballOutputP31N21,
    nodeChecks_of_five (s := nodeShift 31) rfl oballGroupP31N22G0 oballGroupP31N22G1
      oballGroupP31N22G2 oballGroupP31N22G3 oballGroupP31N22G4 oballOutputP31N22,
    nodeChecks_of_five (s := nodeShift 31) rfl oballGroupP31N23G0 oballGroupP31N23G1
      oballGroupP31N23G2 oballGroupP31N23G3 oballGroupP31N23G4 oballOutputP31N23,
    nodeChecks_of_five (s := nodeShift 31) rfl oballGroupP31N24G0 oballGroupP31N24G1
      oballGroupP31N24G2 oballGroupP31N24G3 oballGroupP31N24G4 oballOutputP31N24,
    nodeChecks_of_five (s := nodeShift 31) rfl oballGroupP31N25G0 oballGroupP31N25G1
      oballGroupP31N25G2 oballGroupP31N25G3 oballGroupP31N25G4 oballOutputP31N25,
    nodeChecks_of_five (s := nodeShift 31) rfl oballGroupP31N26G0 oballGroupP31N26G1
      oballGroupP31N26G2 oballGroupP31N26G3 oballGroupP31N26G4 oballOutputP31N26,
    nodeChecks_of_five (s := nodeShift 31) rfl oballGroupP31N27G0 oballGroupP31N27G1
      oballGroupP31N27G2 oballGroupP31N27G3 oballGroupP31N27G4 oballOutputP31N27,
    nodeChecks_of_five (s := nodeShift 31) rfl oballGroupP31N28G0 oballGroupP31N28G1
      oballGroupP31N28G2 oballGroupP31N28G3 oballGroupP31N28G4 oballOutputP31N28,
    nodeChecks_of_five (s := nodeShift 31) rfl oballGroupP31N29G0 oballGroupP31N29G1
      oballGroupP31N29G2 oballGroupP31N29G3 oballGroupP31N29G4 oballOutputP31N29,
    nodeChecks_of_five (s := nodeShift 31) rfl oballGroupP31N30G0 oballGroupP31N30G1
      oballGroupP31N30G2 oballGroupP31N30G3 oballGroupP31N30G4 oballOutputP31N30,
    nodeChecks_of_five (s := nodeShift 31) rfl oballGroupP31N31G0 oballGroupP31N31G1
      oballGroupP31N31G2 oballGroupP31N31G3 oballGroupP31N31G4 oballOutputP31N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `31`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP31G0 : ℕ := kernel_nat% (panelSumNat 31 0 oballPanelOutP31)

/-- The literal of the block `0` of panel `31` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP31G0 :
    (oballPanelSumP31G0 : ℤ) = panelSumInt 31 0 oballPanelOutP31 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `31`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP31G1 : ℕ := kernel_nat% (panelSumNat 31 1 oballPanelOutP31)

/-- The literal of the block `1` of panel `31` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP31G1 :
    (oballPanelSumP31G1 : ℤ) = panelSumInt 31 1 oballPanelOutP31 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `31`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP31G2 : ℕ := kernel_nat% (panelSumNat 31 2 oballPanelOutP31)

/-- The literal of the block `2` of panel `31` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP31G2 :
    (oballPanelSumP31G2 : ℤ) = panelSumInt 31 2 oballPanelOutP31 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `31`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP31G3 : ℕ := kernel_nat% (panelSumNat 31 3 oballPanelOutP31)

/-- The literal of the block `3` of panel `31` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP31G3 :
    (oballPanelSumP31G3 : ℤ) = panelSumInt 31 3 oballPanelOutP31 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `31`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP31G4 : ℕ := kernel_nat% (panelSumNat 31 4 oballPanelOutP31)

/-- The literal of the block `4` of panel `31` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP31G4 :
    (oballPanelSumP31G4 : ℤ) = panelSumInt 31 4 oballPanelOutP31 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `31`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP31 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP31G0, oballPanelSumP31G1, oballPanelSumP31G2, oballPanelSumP31G3,
    oballPanelSumP31G4] g 0

/-- **The sums of the rule on panel `31`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 31` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP31 : ∀ g < 5, (oballPanelSumsP31 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 31 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 31 g fun i hi ↦ (oballPanelChecksP31 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP31G0, oballPanelSumEqP31G1, oballPanelSumEqP31G2,
    oballPanelSumEqP31G3, oballPanelSumEqP31G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
