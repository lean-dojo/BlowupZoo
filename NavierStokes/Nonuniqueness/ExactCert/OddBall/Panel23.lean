/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P23Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P23Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P23Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P23Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P23Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P23Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P23Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P23Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `23`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `23` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP23` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP23` (one example): `NodeChecks 23 i (oballPanelOutP23 i)` for `i < 32`.
* `oballPanelSumP23G<g>`, `oballPanelSumEqP23G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP23`, `oballPanelPairSumP23` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 23` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 23` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP23N<i>G<g>`,
`oballOutputP23N<i>` of the node modules `P23Q0.lean` to `P23Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `23`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP23 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP23N0, oballOutP23N1, oballOutP23N2, oballOutP23N3, oballOutP23N4,
    oballOutP23N5, oballOutP23N6, oballOutP23N7, oballOutP23N8, oballOutP23N9,
    oballOutP23N10, oballOutP23N11, oballOutP23N12, oballOutP23N13, oballOutP23N14,
    oballOutP23N15, oballOutP23N16, oballOutP23N17, oballOutP23N18, oballOutP23N19,
    oballOutP23N20, oballOutP23N21, oballOutP23N22, oballOutP23N23, oballOutP23N24,
    oballOutP23N25, oballOutP23N26, oballOutP23N27, oballOutP23N28, oballOutP23N29,
    oballOutP23N30, oballOutP23N31] i 0

/-- **Every node of panel `23` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP23 : ∀ i < 32, NodeChecks 23 i (oballPanelOutP23 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 23) rfl oballGroupP23N0G0 oballGroupP23N0G1 oballGroupP23N0G2
      oballGroupP23N0G3 oballGroupP23N0G4 oballOutputP23N0,
    nodeChecks_of_five (s := nodeShift 23) rfl oballGroupP23N1G0 oballGroupP23N1G1 oballGroupP23N1G2
      oballGroupP23N1G3 oballGroupP23N1G4 oballOutputP23N1,
    nodeChecks_of_five (s := nodeShift 23) rfl oballGroupP23N2G0 oballGroupP23N2G1 oballGroupP23N2G2
      oballGroupP23N2G3 oballGroupP23N2G4 oballOutputP23N2,
    nodeChecks_of_five (s := nodeShift 23) rfl oballGroupP23N3G0 oballGroupP23N3G1 oballGroupP23N3G2
      oballGroupP23N3G3 oballGroupP23N3G4 oballOutputP23N3,
    nodeChecks_of_five (s := nodeShift 23) rfl oballGroupP23N4G0 oballGroupP23N4G1 oballGroupP23N4G2
      oballGroupP23N4G3 oballGroupP23N4G4 oballOutputP23N4,
    nodeChecks_of_five (s := nodeShift 23) rfl oballGroupP23N5G0 oballGroupP23N5G1 oballGroupP23N5G2
      oballGroupP23N5G3 oballGroupP23N5G4 oballOutputP23N5,
    nodeChecks_of_five (s := nodeShift 23) rfl oballGroupP23N6G0 oballGroupP23N6G1 oballGroupP23N6G2
      oballGroupP23N6G3 oballGroupP23N6G4 oballOutputP23N6,
    nodeChecks_of_five (s := nodeShift 23) rfl oballGroupP23N7G0 oballGroupP23N7G1 oballGroupP23N7G2
      oballGroupP23N7G3 oballGroupP23N7G4 oballOutputP23N7,
    nodeChecks_of_five (s := nodeShift 23) rfl oballGroupP23N8G0 oballGroupP23N8G1 oballGroupP23N8G2
      oballGroupP23N8G3 oballGroupP23N8G4 oballOutputP23N8,
    nodeChecks_of_five (s := nodeShift 23) rfl oballGroupP23N9G0 oballGroupP23N9G1 oballGroupP23N9G2
      oballGroupP23N9G3 oballGroupP23N9G4 oballOutputP23N9,
    nodeChecks_of_five (s := nodeShift 23) rfl oballGroupP23N10G0 oballGroupP23N10G1
      oballGroupP23N10G2 oballGroupP23N10G3 oballGroupP23N10G4 oballOutputP23N10,
    nodeChecks_of_five (s := nodeShift 23) rfl oballGroupP23N11G0 oballGroupP23N11G1
      oballGroupP23N11G2 oballGroupP23N11G3 oballGroupP23N11G4 oballOutputP23N11,
    nodeChecks_of_five (s := nodeShift 23) rfl oballGroupP23N12G0 oballGroupP23N12G1
      oballGroupP23N12G2 oballGroupP23N12G3 oballGroupP23N12G4 oballOutputP23N12,
    nodeChecks_of_five (s := nodeShift 23) rfl oballGroupP23N13G0 oballGroupP23N13G1
      oballGroupP23N13G2 oballGroupP23N13G3 oballGroupP23N13G4 oballOutputP23N13,
    nodeChecks_of_five (s := nodeShift 23) rfl oballGroupP23N14G0 oballGroupP23N14G1
      oballGroupP23N14G2 oballGroupP23N14G3 oballGroupP23N14G4 oballOutputP23N14,
    nodeChecks_of_five (s := nodeShift 23) rfl oballGroupP23N15G0 oballGroupP23N15G1
      oballGroupP23N15G2 oballGroupP23N15G3 oballGroupP23N15G4 oballOutputP23N15,
    nodeChecks_of_five (s := nodeShift 23) rfl oballGroupP23N16G0 oballGroupP23N16G1
      oballGroupP23N16G2 oballGroupP23N16G3 oballGroupP23N16G4 oballOutputP23N16,
    nodeChecks_of_five (s := nodeShift 23) rfl oballGroupP23N17G0 oballGroupP23N17G1
      oballGroupP23N17G2 oballGroupP23N17G3 oballGroupP23N17G4 oballOutputP23N17,
    nodeChecks_of_five (s := nodeShift 23) rfl oballGroupP23N18G0 oballGroupP23N18G1
      oballGroupP23N18G2 oballGroupP23N18G3 oballGroupP23N18G4 oballOutputP23N18,
    nodeChecks_of_five (s := nodeShift 23) rfl oballGroupP23N19G0 oballGroupP23N19G1
      oballGroupP23N19G2 oballGroupP23N19G3 oballGroupP23N19G4 oballOutputP23N19,
    nodeChecks_of_five (s := nodeShift 23) rfl oballGroupP23N20G0 oballGroupP23N20G1
      oballGroupP23N20G2 oballGroupP23N20G3 oballGroupP23N20G4 oballOutputP23N20,
    nodeChecks_of_five (s := nodeShift 23) rfl oballGroupP23N21G0 oballGroupP23N21G1
      oballGroupP23N21G2 oballGroupP23N21G3 oballGroupP23N21G4 oballOutputP23N21,
    nodeChecks_of_five (s := nodeShift 23) rfl oballGroupP23N22G0 oballGroupP23N22G1
      oballGroupP23N22G2 oballGroupP23N22G3 oballGroupP23N22G4 oballOutputP23N22,
    nodeChecks_of_five (s := nodeShift 23) rfl oballGroupP23N23G0 oballGroupP23N23G1
      oballGroupP23N23G2 oballGroupP23N23G3 oballGroupP23N23G4 oballOutputP23N23,
    nodeChecks_of_five (s := nodeShift 23) rfl oballGroupP23N24G0 oballGroupP23N24G1
      oballGroupP23N24G2 oballGroupP23N24G3 oballGroupP23N24G4 oballOutputP23N24,
    nodeChecks_of_five (s := nodeShift 23) rfl oballGroupP23N25G0 oballGroupP23N25G1
      oballGroupP23N25G2 oballGroupP23N25G3 oballGroupP23N25G4 oballOutputP23N25,
    nodeChecks_of_five (s := nodeShift 23) rfl oballGroupP23N26G0 oballGroupP23N26G1
      oballGroupP23N26G2 oballGroupP23N26G3 oballGroupP23N26G4 oballOutputP23N26,
    nodeChecks_of_five (s := nodeShift 23) rfl oballGroupP23N27G0 oballGroupP23N27G1
      oballGroupP23N27G2 oballGroupP23N27G3 oballGroupP23N27G4 oballOutputP23N27,
    nodeChecks_of_five (s := nodeShift 23) rfl oballGroupP23N28G0 oballGroupP23N28G1
      oballGroupP23N28G2 oballGroupP23N28G3 oballGroupP23N28G4 oballOutputP23N28,
    nodeChecks_of_five (s := nodeShift 23) rfl oballGroupP23N29G0 oballGroupP23N29G1
      oballGroupP23N29G2 oballGroupP23N29G3 oballGroupP23N29G4 oballOutputP23N29,
    nodeChecks_of_five (s := nodeShift 23) rfl oballGroupP23N30G0 oballGroupP23N30G1
      oballGroupP23N30G2 oballGroupP23N30G3 oballGroupP23N30G4 oballOutputP23N30,
    nodeChecks_of_five (s := nodeShift 23) rfl oballGroupP23N31G0 oballGroupP23N31G1
      oballGroupP23N31G2 oballGroupP23N31G3 oballGroupP23N31G4 oballOutputP23N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `23`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP23G0 : ℕ := kernel_nat% (panelSumNat 23 0 oballPanelOutP23)

/-- The literal of the block `0` of panel `23` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP23G0 :
    (oballPanelSumP23G0 : ℤ) = panelSumInt 23 0 oballPanelOutP23 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `23`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP23G1 : ℕ := kernel_nat% (panelSumNat 23 1 oballPanelOutP23)

/-- The literal of the block `1` of panel `23` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP23G1 :
    (oballPanelSumP23G1 : ℤ) = panelSumInt 23 1 oballPanelOutP23 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `23`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP23G2 : ℕ := kernel_nat% (panelSumNat 23 2 oballPanelOutP23)

/-- The literal of the block `2` of panel `23` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP23G2 :
    (oballPanelSumP23G2 : ℤ) = panelSumInt 23 2 oballPanelOutP23 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `23`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP23G3 : ℕ := kernel_nat% (panelSumNat 23 3 oballPanelOutP23)

/-- The literal of the block `3` of panel `23` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP23G3 :
    (oballPanelSumP23G3 : ℤ) = panelSumInt 23 3 oballPanelOutP23 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `23`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP23G4 : ℕ := kernel_nat% (panelSumNat 23 4 oballPanelOutP23)

/-- The literal of the block `4` of panel `23` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP23G4 :
    (oballPanelSumP23G4 : ℤ) = panelSumInt 23 4 oballPanelOutP23 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `23`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP23 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP23G0, oballPanelSumP23G1, oballPanelSumP23G2, oballPanelSumP23G3,
    oballPanelSumP23G4] g 0

/-- **The sums of the rule on panel `23`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 23` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP23 : ∀ g < 5, (oballPanelSumsP23 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 23 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 23 g fun i hi ↦ (oballPanelChecksP23 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP23G0, oballPanelSumEqP23G1, oballPanelSumEqP23G2,
    oballPanelSumEqP23G3, oballPanelSumEqP23G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
