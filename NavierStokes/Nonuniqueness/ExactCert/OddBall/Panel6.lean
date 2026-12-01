/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P6Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P6Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P6Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P6Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P6Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P6Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P6Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P6Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `6`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `6` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP6` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP6` (one example): `NodeChecks 6 i (oballPanelOutP6 i)` for `i < 32`.
* `oballPanelSumP6G<g>`, `oballPanelSumEqP6G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP6`, `oballPanelPairSumP6` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 6` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 6` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP6N<i>G<g>`,
`oballOutputP6N<i>` of the node modules `P6Q0.lean` to `P6Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `6`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP6 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP6N0, oballOutP6N1, oballOutP6N2, oballOutP6N3, oballOutP6N4, oballOutP6N5,
    oballOutP6N6, oballOutP6N7, oballOutP6N8, oballOutP6N9, oballOutP6N10, oballOutP6N11,
    oballOutP6N12, oballOutP6N13, oballOutP6N14, oballOutP6N15, oballOutP6N16,
    oballOutP6N17, oballOutP6N18, oballOutP6N19, oballOutP6N20, oballOutP6N21,
    oballOutP6N22, oballOutP6N23, oballOutP6N24, oballOutP6N25, oballOutP6N26,
    oballOutP6N27, oballOutP6N28, oballOutP6N29, oballOutP6N30, oballOutP6N31] i 0

/-- **Every node of panel `6` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP6 : ∀ i < 32, NodeChecks 6 i (oballPanelOutP6 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 6) rfl oballGroupP6N0G0 oballGroupP6N0G1 oballGroupP6N0G2
      oballGroupP6N0G3 oballGroupP6N0G4 oballOutputP6N0,
    nodeChecks_of_five (s := nodeShift 6) rfl oballGroupP6N1G0 oballGroupP6N1G1 oballGroupP6N1G2
      oballGroupP6N1G3 oballGroupP6N1G4 oballOutputP6N1,
    nodeChecks_of_five (s := nodeShift 6) rfl oballGroupP6N2G0 oballGroupP6N2G1 oballGroupP6N2G2
      oballGroupP6N2G3 oballGroupP6N2G4 oballOutputP6N2,
    nodeChecks_of_five (s := nodeShift 6) rfl oballGroupP6N3G0 oballGroupP6N3G1 oballGroupP6N3G2
      oballGroupP6N3G3 oballGroupP6N3G4 oballOutputP6N3,
    nodeChecks_of_five (s := nodeShift 6) rfl oballGroupP6N4G0 oballGroupP6N4G1 oballGroupP6N4G2
      oballGroupP6N4G3 oballGroupP6N4G4 oballOutputP6N4,
    nodeChecks_of_five (s := nodeShift 6) rfl oballGroupP6N5G0 oballGroupP6N5G1 oballGroupP6N5G2
      oballGroupP6N5G3 oballGroupP6N5G4 oballOutputP6N5,
    nodeChecks_of_five (s := nodeShift 6) rfl oballGroupP6N6G0 oballGroupP6N6G1 oballGroupP6N6G2
      oballGroupP6N6G3 oballGroupP6N6G4 oballOutputP6N6,
    nodeChecks_of_five (s := nodeShift 6) rfl oballGroupP6N7G0 oballGroupP6N7G1 oballGroupP6N7G2
      oballGroupP6N7G3 oballGroupP6N7G4 oballOutputP6N7,
    nodeChecks_of_five (s := nodeShift 6) rfl oballGroupP6N8G0 oballGroupP6N8G1 oballGroupP6N8G2
      oballGroupP6N8G3 oballGroupP6N8G4 oballOutputP6N8,
    nodeChecks_of_five (s := nodeShift 6) rfl oballGroupP6N9G0 oballGroupP6N9G1 oballGroupP6N9G2
      oballGroupP6N9G3 oballGroupP6N9G4 oballOutputP6N9,
    nodeChecks_of_five (s := nodeShift 6) rfl oballGroupP6N10G0 oballGroupP6N10G1 oballGroupP6N10G2
      oballGroupP6N10G3 oballGroupP6N10G4 oballOutputP6N10,
    nodeChecks_of_five (s := nodeShift 6) rfl oballGroupP6N11G0 oballGroupP6N11G1 oballGroupP6N11G2
      oballGroupP6N11G3 oballGroupP6N11G4 oballOutputP6N11,
    nodeChecks_of_five (s := nodeShift 6) rfl oballGroupP6N12G0 oballGroupP6N12G1 oballGroupP6N12G2
      oballGroupP6N12G3 oballGroupP6N12G4 oballOutputP6N12,
    nodeChecks_of_five (s := nodeShift 6) rfl oballGroupP6N13G0 oballGroupP6N13G1 oballGroupP6N13G2
      oballGroupP6N13G3 oballGroupP6N13G4 oballOutputP6N13,
    nodeChecks_of_five (s := nodeShift 6) rfl oballGroupP6N14G0 oballGroupP6N14G1 oballGroupP6N14G2
      oballGroupP6N14G3 oballGroupP6N14G4 oballOutputP6N14,
    nodeChecks_of_five (s := nodeShift 6) rfl oballGroupP6N15G0 oballGroupP6N15G1 oballGroupP6N15G2
      oballGroupP6N15G3 oballGroupP6N15G4 oballOutputP6N15,
    nodeChecks_of_five (s := nodeShift 6) rfl oballGroupP6N16G0 oballGroupP6N16G1 oballGroupP6N16G2
      oballGroupP6N16G3 oballGroupP6N16G4 oballOutputP6N16,
    nodeChecks_of_five (s := nodeShift 6) rfl oballGroupP6N17G0 oballGroupP6N17G1 oballGroupP6N17G2
      oballGroupP6N17G3 oballGroupP6N17G4 oballOutputP6N17,
    nodeChecks_of_five (s := nodeShift 6) rfl oballGroupP6N18G0 oballGroupP6N18G1 oballGroupP6N18G2
      oballGroupP6N18G3 oballGroupP6N18G4 oballOutputP6N18,
    nodeChecks_of_five (s := nodeShift 6) rfl oballGroupP6N19G0 oballGroupP6N19G1 oballGroupP6N19G2
      oballGroupP6N19G3 oballGroupP6N19G4 oballOutputP6N19,
    nodeChecks_of_five (s := nodeShift 6) rfl oballGroupP6N20G0 oballGroupP6N20G1 oballGroupP6N20G2
      oballGroupP6N20G3 oballGroupP6N20G4 oballOutputP6N20,
    nodeChecks_of_five (s := nodeShift 6) rfl oballGroupP6N21G0 oballGroupP6N21G1 oballGroupP6N21G2
      oballGroupP6N21G3 oballGroupP6N21G4 oballOutputP6N21,
    nodeChecks_of_five (s := nodeShift 6) rfl oballGroupP6N22G0 oballGroupP6N22G1 oballGroupP6N22G2
      oballGroupP6N22G3 oballGroupP6N22G4 oballOutputP6N22,
    nodeChecks_of_five (s := nodeShift 6) rfl oballGroupP6N23G0 oballGroupP6N23G1 oballGroupP6N23G2
      oballGroupP6N23G3 oballGroupP6N23G4 oballOutputP6N23,
    nodeChecks_of_five (s := nodeShift 6) rfl oballGroupP6N24G0 oballGroupP6N24G1 oballGroupP6N24G2
      oballGroupP6N24G3 oballGroupP6N24G4 oballOutputP6N24,
    nodeChecks_of_five (s := nodeShift 6) rfl oballGroupP6N25G0 oballGroupP6N25G1 oballGroupP6N25G2
      oballGroupP6N25G3 oballGroupP6N25G4 oballOutputP6N25,
    nodeChecks_of_five (s := nodeShift 6) rfl oballGroupP6N26G0 oballGroupP6N26G1 oballGroupP6N26G2
      oballGroupP6N26G3 oballGroupP6N26G4 oballOutputP6N26,
    nodeChecks_of_five (s := nodeShift 6) rfl oballGroupP6N27G0 oballGroupP6N27G1 oballGroupP6N27G2
      oballGroupP6N27G3 oballGroupP6N27G4 oballOutputP6N27,
    nodeChecks_of_five (s := nodeShift 6) rfl oballGroupP6N28G0 oballGroupP6N28G1 oballGroupP6N28G2
      oballGroupP6N28G3 oballGroupP6N28G4 oballOutputP6N28,
    nodeChecks_of_five (s := nodeShift 6) rfl oballGroupP6N29G0 oballGroupP6N29G1 oballGroupP6N29G2
      oballGroupP6N29G3 oballGroupP6N29G4 oballOutputP6N29,
    nodeChecks_of_five (s := nodeShift 6) rfl oballGroupP6N30G0 oballGroupP6N30G1 oballGroupP6N30G2
      oballGroupP6N30G3 oballGroupP6N30G4 oballOutputP6N30,
    nodeChecks_of_five (s := nodeShift 6) rfl oballGroupP6N31G0 oballGroupP6N31G1 oballGroupP6N31G2
      oballGroupP6N31G3 oballGroupP6N31G4 oballOutputP6N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `6`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP6G0 : ℕ := kernel_nat% (panelSumNat 6 0 oballPanelOutP6)

/-- The literal of the block `0` of panel `6` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP6G0 :
    (oballPanelSumP6G0 : ℤ) = panelSumInt 6 0 oballPanelOutP6 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `6`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP6G1 : ℕ := kernel_nat% (panelSumNat 6 1 oballPanelOutP6)

/-- The literal of the block `1` of panel `6` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP6G1 :
    (oballPanelSumP6G1 : ℤ) = panelSumInt 6 1 oballPanelOutP6 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `6`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP6G2 : ℕ := kernel_nat% (panelSumNat 6 2 oballPanelOutP6)

/-- The literal of the block `2` of panel `6` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP6G2 :
    (oballPanelSumP6G2 : ℤ) = panelSumInt 6 2 oballPanelOutP6 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `6`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP6G3 : ℕ := kernel_nat% (panelSumNat 6 3 oballPanelOutP6)

/-- The literal of the block `3` of panel `6` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP6G3 :
    (oballPanelSumP6G3 : ℤ) = panelSumInt 6 3 oballPanelOutP6 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `6`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP6G4 : ℕ := kernel_nat% (panelSumNat 6 4 oballPanelOutP6)

/-- The literal of the block `4` of panel `6` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP6G4 :
    (oballPanelSumP6G4 : ℤ) = panelSumInt 6 4 oballPanelOutP6 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `6`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP6 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP6G0, oballPanelSumP6G1, oballPanelSumP6G2, oballPanelSumP6G3,
    oballPanelSumP6G4] g 0

/-- **The sums of the rule on panel `6`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 6` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP6 : ∀ g < 5, (oballPanelSumsP6 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 6 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 6 g fun i hi ↦ (oballPanelChecksP6 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP6G0, oballPanelSumEqP6G1, oballPanelSumEqP6G2, oballPanelSumEqP6G3,
    oballPanelSumEqP6G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
