/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P22Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P22Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P22Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P22Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P22Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P22Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P22Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P22Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `22`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `22` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP22` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP22` (one example): `NodeChecks 22 i (oballPanelOutP22 i)` for `i < 32`.
* `oballPanelSumP22G<g>`, `oballPanelSumEqP22G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP22`, `oballPanelPairSumP22` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 22` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 22` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP22N<i>G<g>`,
`oballOutputP22N<i>` of the node modules `P22Q0.lean` to `P22Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `22`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP22 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP22N0, oballOutP22N1, oballOutP22N2, oballOutP22N3, oballOutP22N4,
    oballOutP22N5, oballOutP22N6, oballOutP22N7, oballOutP22N8, oballOutP22N9,
    oballOutP22N10, oballOutP22N11, oballOutP22N12, oballOutP22N13, oballOutP22N14,
    oballOutP22N15, oballOutP22N16, oballOutP22N17, oballOutP22N18, oballOutP22N19,
    oballOutP22N20, oballOutP22N21, oballOutP22N22, oballOutP22N23, oballOutP22N24,
    oballOutP22N25, oballOutP22N26, oballOutP22N27, oballOutP22N28, oballOutP22N29,
    oballOutP22N30, oballOutP22N31] i 0

/-- **Every node of panel `22` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP22 : ∀ i < 32, NodeChecks 22 i (oballPanelOutP22 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 22) rfl oballGroupP22N0G0 oballGroupP22N0G1 oballGroupP22N0G2
      oballGroupP22N0G3 oballGroupP22N0G4 oballOutputP22N0,
    nodeChecks_of_five (s := nodeShift 22) rfl oballGroupP22N1G0 oballGroupP22N1G1 oballGroupP22N1G2
      oballGroupP22N1G3 oballGroupP22N1G4 oballOutputP22N1,
    nodeChecks_of_five (s := nodeShift 22) rfl oballGroupP22N2G0 oballGroupP22N2G1 oballGroupP22N2G2
      oballGroupP22N2G3 oballGroupP22N2G4 oballOutputP22N2,
    nodeChecks_of_five (s := nodeShift 22) rfl oballGroupP22N3G0 oballGroupP22N3G1 oballGroupP22N3G2
      oballGroupP22N3G3 oballGroupP22N3G4 oballOutputP22N3,
    nodeChecks_of_five (s := nodeShift 22) rfl oballGroupP22N4G0 oballGroupP22N4G1 oballGroupP22N4G2
      oballGroupP22N4G3 oballGroupP22N4G4 oballOutputP22N4,
    nodeChecks_of_five (s := nodeShift 22) rfl oballGroupP22N5G0 oballGroupP22N5G1 oballGroupP22N5G2
      oballGroupP22N5G3 oballGroupP22N5G4 oballOutputP22N5,
    nodeChecks_of_five (s := nodeShift 22) rfl oballGroupP22N6G0 oballGroupP22N6G1 oballGroupP22N6G2
      oballGroupP22N6G3 oballGroupP22N6G4 oballOutputP22N6,
    nodeChecks_of_five (s := nodeShift 22) rfl oballGroupP22N7G0 oballGroupP22N7G1 oballGroupP22N7G2
      oballGroupP22N7G3 oballGroupP22N7G4 oballOutputP22N7,
    nodeChecks_of_five (s := nodeShift 22) rfl oballGroupP22N8G0 oballGroupP22N8G1 oballGroupP22N8G2
      oballGroupP22N8G3 oballGroupP22N8G4 oballOutputP22N8,
    nodeChecks_of_five (s := nodeShift 22) rfl oballGroupP22N9G0 oballGroupP22N9G1 oballGroupP22N9G2
      oballGroupP22N9G3 oballGroupP22N9G4 oballOutputP22N9,
    nodeChecks_of_five (s := nodeShift 22) rfl oballGroupP22N10G0 oballGroupP22N10G1
      oballGroupP22N10G2 oballGroupP22N10G3 oballGroupP22N10G4 oballOutputP22N10,
    nodeChecks_of_five (s := nodeShift 22) rfl oballGroupP22N11G0 oballGroupP22N11G1
      oballGroupP22N11G2 oballGroupP22N11G3 oballGroupP22N11G4 oballOutputP22N11,
    nodeChecks_of_five (s := nodeShift 22) rfl oballGroupP22N12G0 oballGroupP22N12G1
      oballGroupP22N12G2 oballGroupP22N12G3 oballGroupP22N12G4 oballOutputP22N12,
    nodeChecks_of_five (s := nodeShift 22) rfl oballGroupP22N13G0 oballGroupP22N13G1
      oballGroupP22N13G2 oballGroupP22N13G3 oballGroupP22N13G4 oballOutputP22N13,
    nodeChecks_of_five (s := nodeShift 22) rfl oballGroupP22N14G0 oballGroupP22N14G1
      oballGroupP22N14G2 oballGroupP22N14G3 oballGroupP22N14G4 oballOutputP22N14,
    nodeChecks_of_five (s := nodeShift 22) rfl oballGroupP22N15G0 oballGroupP22N15G1
      oballGroupP22N15G2 oballGroupP22N15G3 oballGroupP22N15G4 oballOutputP22N15,
    nodeChecks_of_five (s := nodeShift 22) rfl oballGroupP22N16G0 oballGroupP22N16G1
      oballGroupP22N16G2 oballGroupP22N16G3 oballGroupP22N16G4 oballOutputP22N16,
    nodeChecks_of_five (s := nodeShift 22) rfl oballGroupP22N17G0 oballGroupP22N17G1
      oballGroupP22N17G2 oballGroupP22N17G3 oballGroupP22N17G4 oballOutputP22N17,
    nodeChecks_of_five (s := nodeShift 22) rfl oballGroupP22N18G0 oballGroupP22N18G1
      oballGroupP22N18G2 oballGroupP22N18G3 oballGroupP22N18G4 oballOutputP22N18,
    nodeChecks_of_five (s := nodeShift 22) rfl oballGroupP22N19G0 oballGroupP22N19G1
      oballGroupP22N19G2 oballGroupP22N19G3 oballGroupP22N19G4 oballOutputP22N19,
    nodeChecks_of_five (s := nodeShift 22) rfl oballGroupP22N20G0 oballGroupP22N20G1
      oballGroupP22N20G2 oballGroupP22N20G3 oballGroupP22N20G4 oballOutputP22N20,
    nodeChecks_of_five (s := nodeShift 22) rfl oballGroupP22N21G0 oballGroupP22N21G1
      oballGroupP22N21G2 oballGroupP22N21G3 oballGroupP22N21G4 oballOutputP22N21,
    nodeChecks_of_five (s := nodeShift 22) rfl oballGroupP22N22G0 oballGroupP22N22G1
      oballGroupP22N22G2 oballGroupP22N22G3 oballGroupP22N22G4 oballOutputP22N22,
    nodeChecks_of_five (s := nodeShift 22) rfl oballGroupP22N23G0 oballGroupP22N23G1
      oballGroupP22N23G2 oballGroupP22N23G3 oballGroupP22N23G4 oballOutputP22N23,
    nodeChecks_of_five (s := nodeShift 22) rfl oballGroupP22N24G0 oballGroupP22N24G1
      oballGroupP22N24G2 oballGroupP22N24G3 oballGroupP22N24G4 oballOutputP22N24,
    nodeChecks_of_five (s := nodeShift 22) rfl oballGroupP22N25G0 oballGroupP22N25G1
      oballGroupP22N25G2 oballGroupP22N25G3 oballGroupP22N25G4 oballOutputP22N25,
    nodeChecks_of_five (s := nodeShift 22) rfl oballGroupP22N26G0 oballGroupP22N26G1
      oballGroupP22N26G2 oballGroupP22N26G3 oballGroupP22N26G4 oballOutputP22N26,
    nodeChecks_of_five (s := nodeShift 22) rfl oballGroupP22N27G0 oballGroupP22N27G1
      oballGroupP22N27G2 oballGroupP22N27G3 oballGroupP22N27G4 oballOutputP22N27,
    nodeChecks_of_five (s := nodeShift 22) rfl oballGroupP22N28G0 oballGroupP22N28G1
      oballGroupP22N28G2 oballGroupP22N28G3 oballGroupP22N28G4 oballOutputP22N28,
    nodeChecks_of_five (s := nodeShift 22) rfl oballGroupP22N29G0 oballGroupP22N29G1
      oballGroupP22N29G2 oballGroupP22N29G3 oballGroupP22N29G4 oballOutputP22N29,
    nodeChecks_of_five (s := nodeShift 22) rfl oballGroupP22N30G0 oballGroupP22N30G1
      oballGroupP22N30G2 oballGroupP22N30G3 oballGroupP22N30G4 oballOutputP22N30,
    nodeChecks_of_five (s := nodeShift 22) rfl oballGroupP22N31G0 oballGroupP22N31G1
      oballGroupP22N31G2 oballGroupP22N31G3 oballGroupP22N31G4 oballOutputP22N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `22`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP22G0 : ℕ := kernel_nat% (panelSumNat 22 0 oballPanelOutP22)

/-- The literal of the block `0` of panel `22` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP22G0 :
    (oballPanelSumP22G0 : ℤ) = panelSumInt 22 0 oballPanelOutP22 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `22`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP22G1 : ℕ := kernel_nat% (panelSumNat 22 1 oballPanelOutP22)

/-- The literal of the block `1` of panel `22` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP22G1 :
    (oballPanelSumP22G1 : ℤ) = panelSumInt 22 1 oballPanelOutP22 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `22`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP22G2 : ℕ := kernel_nat% (panelSumNat 22 2 oballPanelOutP22)

/-- The literal of the block `2` of panel `22` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP22G2 :
    (oballPanelSumP22G2 : ℤ) = panelSumInt 22 2 oballPanelOutP22 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `22`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP22G3 : ℕ := kernel_nat% (panelSumNat 22 3 oballPanelOutP22)

/-- The literal of the block `3` of panel `22` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP22G3 :
    (oballPanelSumP22G3 : ℤ) = panelSumInt 22 3 oballPanelOutP22 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `22`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP22G4 : ℕ := kernel_nat% (panelSumNat 22 4 oballPanelOutP22)

/-- The literal of the block `4` of panel `22` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP22G4 :
    (oballPanelSumP22G4 : ℤ) = panelSumInt 22 4 oballPanelOutP22 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `22`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP22 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP22G0, oballPanelSumP22G1, oballPanelSumP22G2, oballPanelSumP22G3,
    oballPanelSumP22G4] g 0

/-- **The sums of the rule on panel `22`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 22` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP22 : ∀ g < 5, (oballPanelSumsP22 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 22 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 22 g fun i hi ↦ (oballPanelChecksP22 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP22G0, oballPanelSumEqP22G1, oballPanelSumEqP22G2,
    oballPanelSumEqP22G3, oballPanelSumEqP22G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
