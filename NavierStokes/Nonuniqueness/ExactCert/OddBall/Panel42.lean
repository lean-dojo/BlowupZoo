/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P42Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P42Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P42Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P42Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P42Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P42Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P42Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P42Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `42`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `42` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP42` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP42` (one example): `NodeChecks 42 i (oballPanelOutP42 i)` for `i < 32`.
* `oballPanelSumP42G<g>`, `oballPanelSumEqP42G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP42`, `oballPanelPairSumP42` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 42` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 42` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP42N<i>G<g>`,
`oballOutputP42N<i>` of the node modules `P42Q0.lean` to `P42Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `42`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP42 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP42N0, oballOutP42N1, oballOutP42N2, oballOutP42N3, oballOutP42N4,
    oballOutP42N5, oballOutP42N6, oballOutP42N7, oballOutP42N8, oballOutP42N9,
    oballOutP42N10, oballOutP42N11, oballOutP42N12, oballOutP42N13, oballOutP42N14,
    oballOutP42N15, oballOutP42N16, oballOutP42N17, oballOutP42N18, oballOutP42N19,
    oballOutP42N20, oballOutP42N21, oballOutP42N22, oballOutP42N23, oballOutP42N24,
    oballOutP42N25, oballOutP42N26, oballOutP42N27, oballOutP42N28, oballOutP42N29,
    oballOutP42N30, oballOutP42N31] i 0

/-- **Every node of panel `42` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP42 : ∀ i < 32, NodeChecks 42 i (oballPanelOutP42 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 42) rfl oballGroupP42N0G0 oballGroupP42N0G1 oballGroupP42N0G2
      oballGroupP42N0G3 oballGroupP42N0G4 oballOutputP42N0,
    nodeChecks_of_five (s := nodeShift 42) rfl oballGroupP42N1G0 oballGroupP42N1G1 oballGroupP42N1G2
      oballGroupP42N1G3 oballGroupP42N1G4 oballOutputP42N1,
    nodeChecks_of_five (s := nodeShift 42) rfl oballGroupP42N2G0 oballGroupP42N2G1 oballGroupP42N2G2
      oballGroupP42N2G3 oballGroupP42N2G4 oballOutputP42N2,
    nodeChecks_of_five (s := nodeShift 42) rfl oballGroupP42N3G0 oballGroupP42N3G1 oballGroupP42N3G2
      oballGroupP42N3G3 oballGroupP42N3G4 oballOutputP42N3,
    nodeChecks_of_five (s := nodeShift 42) rfl oballGroupP42N4G0 oballGroupP42N4G1 oballGroupP42N4G2
      oballGroupP42N4G3 oballGroupP42N4G4 oballOutputP42N4,
    nodeChecks_of_five (s := nodeShift 42) rfl oballGroupP42N5G0 oballGroupP42N5G1 oballGroupP42N5G2
      oballGroupP42N5G3 oballGroupP42N5G4 oballOutputP42N5,
    nodeChecks_of_five (s := nodeShift 42) rfl oballGroupP42N6G0 oballGroupP42N6G1 oballGroupP42N6G2
      oballGroupP42N6G3 oballGroupP42N6G4 oballOutputP42N6,
    nodeChecks_of_five (s := nodeShift 42) rfl oballGroupP42N7G0 oballGroupP42N7G1 oballGroupP42N7G2
      oballGroupP42N7G3 oballGroupP42N7G4 oballOutputP42N7,
    nodeChecks_of_five (s := nodeShift 42) rfl oballGroupP42N8G0 oballGroupP42N8G1 oballGroupP42N8G2
      oballGroupP42N8G3 oballGroupP42N8G4 oballOutputP42N8,
    nodeChecks_of_five (s := nodeShift 42) rfl oballGroupP42N9G0 oballGroupP42N9G1 oballGroupP42N9G2
      oballGroupP42N9G3 oballGroupP42N9G4 oballOutputP42N9,
    nodeChecks_of_five (s := nodeShift 42) rfl oballGroupP42N10G0 oballGroupP42N10G1
      oballGroupP42N10G2 oballGroupP42N10G3 oballGroupP42N10G4 oballOutputP42N10,
    nodeChecks_of_five (s := nodeShift 42) rfl oballGroupP42N11G0 oballGroupP42N11G1
      oballGroupP42N11G2 oballGroupP42N11G3 oballGroupP42N11G4 oballOutputP42N11,
    nodeChecks_of_five (s := nodeShift 42) rfl oballGroupP42N12G0 oballGroupP42N12G1
      oballGroupP42N12G2 oballGroupP42N12G3 oballGroupP42N12G4 oballOutputP42N12,
    nodeChecks_of_five (s := nodeShift 42) rfl oballGroupP42N13G0 oballGroupP42N13G1
      oballGroupP42N13G2 oballGroupP42N13G3 oballGroupP42N13G4 oballOutputP42N13,
    nodeChecks_of_five (s := nodeShift 42) rfl oballGroupP42N14G0 oballGroupP42N14G1
      oballGroupP42N14G2 oballGroupP42N14G3 oballGroupP42N14G4 oballOutputP42N14,
    nodeChecks_of_five (s := nodeShift 42) rfl oballGroupP42N15G0 oballGroupP42N15G1
      oballGroupP42N15G2 oballGroupP42N15G3 oballGroupP42N15G4 oballOutputP42N15,
    nodeChecks_of_five (s := nodeShift 42) rfl oballGroupP42N16G0 oballGroupP42N16G1
      oballGroupP42N16G2 oballGroupP42N16G3 oballGroupP42N16G4 oballOutputP42N16,
    nodeChecks_of_five (s := nodeShift 42) rfl oballGroupP42N17G0 oballGroupP42N17G1
      oballGroupP42N17G2 oballGroupP42N17G3 oballGroupP42N17G4 oballOutputP42N17,
    nodeChecks_of_five (s := nodeShift 42) rfl oballGroupP42N18G0 oballGroupP42N18G1
      oballGroupP42N18G2 oballGroupP42N18G3 oballGroupP42N18G4 oballOutputP42N18,
    nodeChecks_of_five (s := nodeShift 42) rfl oballGroupP42N19G0 oballGroupP42N19G1
      oballGroupP42N19G2 oballGroupP42N19G3 oballGroupP42N19G4 oballOutputP42N19,
    nodeChecks_of_five (s := nodeShift 42) rfl oballGroupP42N20G0 oballGroupP42N20G1
      oballGroupP42N20G2 oballGroupP42N20G3 oballGroupP42N20G4 oballOutputP42N20,
    nodeChecks_of_five (s := nodeShift 42) rfl oballGroupP42N21G0 oballGroupP42N21G1
      oballGroupP42N21G2 oballGroupP42N21G3 oballGroupP42N21G4 oballOutputP42N21,
    nodeChecks_of_five (s := nodeShift 42) rfl oballGroupP42N22G0 oballGroupP42N22G1
      oballGroupP42N22G2 oballGroupP42N22G3 oballGroupP42N22G4 oballOutputP42N22,
    nodeChecks_of_five (s := nodeShift 42) rfl oballGroupP42N23G0 oballGroupP42N23G1
      oballGroupP42N23G2 oballGroupP42N23G3 oballGroupP42N23G4 oballOutputP42N23,
    nodeChecks_of_five (s := nodeShift 42) rfl oballGroupP42N24G0 oballGroupP42N24G1
      oballGroupP42N24G2 oballGroupP42N24G3 oballGroupP42N24G4 oballOutputP42N24,
    nodeChecks_of_five (s := nodeShift 42) rfl oballGroupP42N25G0 oballGroupP42N25G1
      oballGroupP42N25G2 oballGroupP42N25G3 oballGroupP42N25G4 oballOutputP42N25,
    nodeChecks_of_five (s := nodeShift 42) rfl oballGroupP42N26G0 oballGroupP42N26G1
      oballGroupP42N26G2 oballGroupP42N26G3 oballGroupP42N26G4 oballOutputP42N26,
    nodeChecks_of_five (s := nodeShift 42) rfl oballGroupP42N27G0 oballGroupP42N27G1
      oballGroupP42N27G2 oballGroupP42N27G3 oballGroupP42N27G4 oballOutputP42N27,
    nodeChecks_of_five (s := nodeShift 42) rfl oballGroupP42N28G0 oballGroupP42N28G1
      oballGroupP42N28G2 oballGroupP42N28G3 oballGroupP42N28G4 oballOutputP42N28,
    nodeChecks_of_five (s := nodeShift 42) rfl oballGroupP42N29G0 oballGroupP42N29G1
      oballGroupP42N29G2 oballGroupP42N29G3 oballGroupP42N29G4 oballOutputP42N29,
    nodeChecks_of_five (s := nodeShift 42) rfl oballGroupP42N30G0 oballGroupP42N30G1
      oballGroupP42N30G2 oballGroupP42N30G3 oballGroupP42N30G4 oballOutputP42N30,
    nodeChecks_of_five (s := nodeShift 42) rfl oballGroupP42N31G0 oballGroupP42N31G1
      oballGroupP42N31G2 oballGroupP42N31G3 oballGroupP42N31G4 oballOutputP42N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `42`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP42G0 : ℕ := kernel_nat% (panelSumNat 42 0 oballPanelOutP42)

/-- The literal of the block `0` of panel `42` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP42G0 :
    (oballPanelSumP42G0 : ℤ) = panelSumInt 42 0 oballPanelOutP42 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `42`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP42G1 : ℕ := kernel_nat% (panelSumNat 42 1 oballPanelOutP42)

/-- The literal of the block `1` of panel `42` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP42G1 :
    (oballPanelSumP42G1 : ℤ) = panelSumInt 42 1 oballPanelOutP42 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `42`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP42G2 : ℕ := kernel_nat% (panelSumNat 42 2 oballPanelOutP42)

/-- The literal of the block `2` of panel `42` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP42G2 :
    (oballPanelSumP42G2 : ℤ) = panelSumInt 42 2 oballPanelOutP42 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `42`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP42G3 : ℕ := kernel_nat% (panelSumNat 42 3 oballPanelOutP42)

/-- The literal of the block `3` of panel `42` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP42G3 :
    (oballPanelSumP42G3 : ℤ) = panelSumInt 42 3 oballPanelOutP42 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `42`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP42G4 : ℕ := kernel_nat% (panelSumNat 42 4 oballPanelOutP42)

/-- The literal of the block `4` of panel `42` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP42G4 :
    (oballPanelSumP42G4 : ℤ) = panelSumInt 42 4 oballPanelOutP42 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `42`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP42 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP42G0, oballPanelSumP42G1, oballPanelSumP42G2, oballPanelSumP42G3,
    oballPanelSumP42G4] g 0

/-- **The sums of the rule on panel `42`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 42` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP42 : ∀ g < 5, (oballPanelSumsP42 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 42 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 42 g fun i hi ↦ (oballPanelChecksP42 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP42G0, oballPanelSumEqP42G1, oballPanelSumEqP42G2,
    oballPanelSumEqP42G3, oballPanelSumEqP42G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
