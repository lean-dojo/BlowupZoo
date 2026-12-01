/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P32Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P32Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P32Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P32Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P32Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P32Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P32Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P32Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `32`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `32` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP32` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP32` (one example): `NodeChecks 32 i (oballPanelOutP32 i)` for `i < 32`.
* `oballPanelSumP32G<g>`, `oballPanelSumEqP32G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP32`, `oballPanelPairSumP32` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 32` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 32` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP32N<i>G<g>`,
`oballOutputP32N<i>` of the node modules `P32Q0.lean` to `P32Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `32`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP32 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP32N0, oballOutP32N1, oballOutP32N2, oballOutP32N3, oballOutP32N4,
    oballOutP32N5, oballOutP32N6, oballOutP32N7, oballOutP32N8, oballOutP32N9,
    oballOutP32N10, oballOutP32N11, oballOutP32N12, oballOutP32N13, oballOutP32N14,
    oballOutP32N15, oballOutP32N16, oballOutP32N17, oballOutP32N18, oballOutP32N19,
    oballOutP32N20, oballOutP32N21, oballOutP32N22, oballOutP32N23, oballOutP32N24,
    oballOutP32N25, oballOutP32N26, oballOutP32N27, oballOutP32N28, oballOutP32N29,
    oballOutP32N30, oballOutP32N31] i 0

/-- **Every node of panel `32` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP32 : ∀ i < 32, NodeChecks 32 i (oballPanelOutP32 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 32) rfl oballGroupP32N0G0 oballGroupP32N0G1 oballGroupP32N0G2
      oballGroupP32N0G3 oballGroupP32N0G4 oballOutputP32N0,
    nodeChecks_of_five (s := nodeShift 32) rfl oballGroupP32N1G0 oballGroupP32N1G1 oballGroupP32N1G2
      oballGroupP32N1G3 oballGroupP32N1G4 oballOutputP32N1,
    nodeChecks_of_five (s := nodeShift 32) rfl oballGroupP32N2G0 oballGroupP32N2G1 oballGroupP32N2G2
      oballGroupP32N2G3 oballGroupP32N2G4 oballOutputP32N2,
    nodeChecks_of_five (s := nodeShift 32) rfl oballGroupP32N3G0 oballGroupP32N3G1 oballGroupP32N3G2
      oballGroupP32N3G3 oballGroupP32N3G4 oballOutputP32N3,
    nodeChecks_of_five (s := nodeShift 32) rfl oballGroupP32N4G0 oballGroupP32N4G1 oballGroupP32N4G2
      oballGroupP32N4G3 oballGroupP32N4G4 oballOutputP32N4,
    nodeChecks_of_five (s := nodeShift 32) rfl oballGroupP32N5G0 oballGroupP32N5G1 oballGroupP32N5G2
      oballGroupP32N5G3 oballGroupP32N5G4 oballOutputP32N5,
    nodeChecks_of_five (s := nodeShift 32) rfl oballGroupP32N6G0 oballGroupP32N6G1 oballGroupP32N6G2
      oballGroupP32N6G3 oballGroupP32N6G4 oballOutputP32N6,
    nodeChecks_of_five (s := nodeShift 32) rfl oballGroupP32N7G0 oballGroupP32N7G1 oballGroupP32N7G2
      oballGroupP32N7G3 oballGroupP32N7G4 oballOutputP32N7,
    nodeChecks_of_five (s := nodeShift 32) rfl oballGroupP32N8G0 oballGroupP32N8G1 oballGroupP32N8G2
      oballGroupP32N8G3 oballGroupP32N8G4 oballOutputP32N8,
    nodeChecks_of_five (s := nodeShift 32) rfl oballGroupP32N9G0 oballGroupP32N9G1 oballGroupP32N9G2
      oballGroupP32N9G3 oballGroupP32N9G4 oballOutputP32N9,
    nodeChecks_of_five (s := nodeShift 32) rfl oballGroupP32N10G0 oballGroupP32N10G1
      oballGroupP32N10G2 oballGroupP32N10G3 oballGroupP32N10G4 oballOutputP32N10,
    nodeChecks_of_five (s := nodeShift 32) rfl oballGroupP32N11G0 oballGroupP32N11G1
      oballGroupP32N11G2 oballGroupP32N11G3 oballGroupP32N11G4 oballOutputP32N11,
    nodeChecks_of_five (s := nodeShift 32) rfl oballGroupP32N12G0 oballGroupP32N12G1
      oballGroupP32N12G2 oballGroupP32N12G3 oballGroupP32N12G4 oballOutputP32N12,
    nodeChecks_of_five (s := nodeShift 32) rfl oballGroupP32N13G0 oballGroupP32N13G1
      oballGroupP32N13G2 oballGroupP32N13G3 oballGroupP32N13G4 oballOutputP32N13,
    nodeChecks_of_five (s := nodeShift 32) rfl oballGroupP32N14G0 oballGroupP32N14G1
      oballGroupP32N14G2 oballGroupP32N14G3 oballGroupP32N14G4 oballOutputP32N14,
    nodeChecks_of_five (s := nodeShift 32) rfl oballGroupP32N15G0 oballGroupP32N15G1
      oballGroupP32N15G2 oballGroupP32N15G3 oballGroupP32N15G4 oballOutputP32N15,
    nodeChecks_of_five (s := nodeShift 32) rfl oballGroupP32N16G0 oballGroupP32N16G1
      oballGroupP32N16G2 oballGroupP32N16G3 oballGroupP32N16G4 oballOutputP32N16,
    nodeChecks_of_five (s := nodeShift 32) rfl oballGroupP32N17G0 oballGroupP32N17G1
      oballGroupP32N17G2 oballGroupP32N17G3 oballGroupP32N17G4 oballOutputP32N17,
    nodeChecks_of_five (s := nodeShift 32) rfl oballGroupP32N18G0 oballGroupP32N18G1
      oballGroupP32N18G2 oballGroupP32N18G3 oballGroupP32N18G4 oballOutputP32N18,
    nodeChecks_of_five (s := nodeShift 32) rfl oballGroupP32N19G0 oballGroupP32N19G1
      oballGroupP32N19G2 oballGroupP32N19G3 oballGroupP32N19G4 oballOutputP32N19,
    nodeChecks_of_five (s := nodeShift 32) rfl oballGroupP32N20G0 oballGroupP32N20G1
      oballGroupP32N20G2 oballGroupP32N20G3 oballGroupP32N20G4 oballOutputP32N20,
    nodeChecks_of_five (s := nodeShift 32) rfl oballGroupP32N21G0 oballGroupP32N21G1
      oballGroupP32N21G2 oballGroupP32N21G3 oballGroupP32N21G4 oballOutputP32N21,
    nodeChecks_of_five (s := nodeShift 32) rfl oballGroupP32N22G0 oballGroupP32N22G1
      oballGroupP32N22G2 oballGroupP32N22G3 oballGroupP32N22G4 oballOutputP32N22,
    nodeChecks_of_five (s := nodeShift 32) rfl oballGroupP32N23G0 oballGroupP32N23G1
      oballGroupP32N23G2 oballGroupP32N23G3 oballGroupP32N23G4 oballOutputP32N23,
    nodeChecks_of_five (s := nodeShift 32) rfl oballGroupP32N24G0 oballGroupP32N24G1
      oballGroupP32N24G2 oballGroupP32N24G3 oballGroupP32N24G4 oballOutputP32N24,
    nodeChecks_of_five (s := nodeShift 32) rfl oballGroupP32N25G0 oballGroupP32N25G1
      oballGroupP32N25G2 oballGroupP32N25G3 oballGroupP32N25G4 oballOutputP32N25,
    nodeChecks_of_five (s := nodeShift 32) rfl oballGroupP32N26G0 oballGroupP32N26G1
      oballGroupP32N26G2 oballGroupP32N26G3 oballGroupP32N26G4 oballOutputP32N26,
    nodeChecks_of_five (s := nodeShift 32) rfl oballGroupP32N27G0 oballGroupP32N27G1
      oballGroupP32N27G2 oballGroupP32N27G3 oballGroupP32N27G4 oballOutputP32N27,
    nodeChecks_of_five (s := nodeShift 32) rfl oballGroupP32N28G0 oballGroupP32N28G1
      oballGroupP32N28G2 oballGroupP32N28G3 oballGroupP32N28G4 oballOutputP32N28,
    nodeChecks_of_five (s := nodeShift 32) rfl oballGroupP32N29G0 oballGroupP32N29G1
      oballGroupP32N29G2 oballGroupP32N29G3 oballGroupP32N29G4 oballOutputP32N29,
    nodeChecks_of_five (s := nodeShift 32) rfl oballGroupP32N30G0 oballGroupP32N30G1
      oballGroupP32N30G2 oballGroupP32N30G3 oballGroupP32N30G4 oballOutputP32N30,
    nodeChecks_of_five (s := nodeShift 32) rfl oballGroupP32N31G0 oballGroupP32N31G1
      oballGroupP32N31G2 oballGroupP32N31G3 oballGroupP32N31G4 oballOutputP32N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `32`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP32G0 : ℕ := kernel_nat% (panelSumNat 32 0 oballPanelOutP32)

/-- The literal of the block `0` of panel `32` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP32G0 :
    (oballPanelSumP32G0 : ℤ) = panelSumInt 32 0 oballPanelOutP32 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `32`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP32G1 : ℕ := kernel_nat% (panelSumNat 32 1 oballPanelOutP32)

/-- The literal of the block `1` of panel `32` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP32G1 :
    (oballPanelSumP32G1 : ℤ) = panelSumInt 32 1 oballPanelOutP32 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `32`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP32G2 : ℕ := kernel_nat% (panelSumNat 32 2 oballPanelOutP32)

/-- The literal of the block `2` of panel `32` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP32G2 :
    (oballPanelSumP32G2 : ℤ) = panelSumInt 32 2 oballPanelOutP32 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `32`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP32G3 : ℕ := kernel_nat% (panelSumNat 32 3 oballPanelOutP32)

/-- The literal of the block `3` of panel `32` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP32G3 :
    (oballPanelSumP32G3 : ℤ) = panelSumInt 32 3 oballPanelOutP32 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `32`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP32G4 : ℕ := kernel_nat% (panelSumNat 32 4 oballPanelOutP32)

/-- The literal of the block `4` of panel `32` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP32G4 :
    (oballPanelSumP32G4 : ℤ) = panelSumInt 32 4 oballPanelOutP32 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `32`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP32 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP32G0, oballPanelSumP32G1, oballPanelSumP32G2, oballPanelSumP32G3,
    oballPanelSumP32G4] g 0

/-- **The sums of the rule on panel `32`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 32` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP32 : ∀ g < 5, (oballPanelSumsP32 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 32 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 32 g fun i hi ↦ (oballPanelChecksP32 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP32G0, oballPanelSumEqP32G1, oballPanelSumEqP32G2,
    oballPanelSumEqP32G3, oballPanelSumEqP32G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
