/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P56Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P56Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P56Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P56Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P56Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P56Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P56Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P56Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `56`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `56` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP56` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP56` (one example): `NodeChecks 56 i (oballPanelOutP56 i)` for `i < 32`.
* `oballPanelSumP56G<g>`, `oballPanelSumEqP56G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP56`, `oballPanelPairSumP56` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 56` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 56` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP56N<i>G<g>`,
`oballOutputP56N<i>` of the node modules `P56Q0.lean` to `P56Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `56`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP56 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP56N0, oballOutP56N1, oballOutP56N2, oballOutP56N3, oballOutP56N4,
    oballOutP56N5, oballOutP56N6, oballOutP56N7, oballOutP56N8, oballOutP56N9,
    oballOutP56N10, oballOutP56N11, oballOutP56N12, oballOutP56N13, oballOutP56N14,
    oballOutP56N15, oballOutP56N16, oballOutP56N17, oballOutP56N18, oballOutP56N19,
    oballOutP56N20, oballOutP56N21, oballOutP56N22, oballOutP56N23, oballOutP56N24,
    oballOutP56N25, oballOutP56N26, oballOutP56N27, oballOutP56N28, oballOutP56N29,
    oballOutP56N30, oballOutP56N31] i 0

/-- **Every node of panel `56` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP56 : ∀ i < 32, NodeChecks 56 i (oballPanelOutP56 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 56) rfl oballGroupP56N0G0 oballGroupP56N0G1 oballGroupP56N0G2
      oballGroupP56N0G3 oballGroupP56N0G4 oballOutputP56N0,
    nodeChecks_of_five (s := nodeShift 56) rfl oballGroupP56N1G0 oballGroupP56N1G1 oballGroupP56N1G2
      oballGroupP56N1G3 oballGroupP56N1G4 oballOutputP56N1,
    nodeChecks_of_five (s := nodeShift 56) rfl oballGroupP56N2G0 oballGroupP56N2G1 oballGroupP56N2G2
      oballGroupP56N2G3 oballGroupP56N2G4 oballOutputP56N2,
    nodeChecks_of_five (s := nodeShift 56) rfl oballGroupP56N3G0 oballGroupP56N3G1 oballGroupP56N3G2
      oballGroupP56N3G3 oballGroupP56N3G4 oballOutputP56N3,
    nodeChecks_of_five (s := nodeShift 56) rfl oballGroupP56N4G0 oballGroupP56N4G1 oballGroupP56N4G2
      oballGroupP56N4G3 oballGroupP56N4G4 oballOutputP56N4,
    nodeChecks_of_five (s := nodeShift 56) rfl oballGroupP56N5G0 oballGroupP56N5G1 oballGroupP56N5G2
      oballGroupP56N5G3 oballGroupP56N5G4 oballOutputP56N5,
    nodeChecks_of_five (s := nodeShift 56) rfl oballGroupP56N6G0 oballGroupP56N6G1 oballGroupP56N6G2
      oballGroupP56N6G3 oballGroupP56N6G4 oballOutputP56N6,
    nodeChecks_of_five (s := nodeShift 56) rfl oballGroupP56N7G0 oballGroupP56N7G1 oballGroupP56N7G2
      oballGroupP56N7G3 oballGroupP56N7G4 oballOutputP56N7,
    nodeChecks_of_five (s := nodeShift 56) rfl oballGroupP56N8G0 oballGroupP56N8G1 oballGroupP56N8G2
      oballGroupP56N8G3 oballGroupP56N8G4 oballOutputP56N8,
    nodeChecks_of_five (s := nodeShift 56) rfl oballGroupP56N9G0 oballGroupP56N9G1 oballGroupP56N9G2
      oballGroupP56N9G3 oballGroupP56N9G4 oballOutputP56N9,
    nodeChecks_of_five (s := nodeShift 56) rfl oballGroupP56N10G0 oballGroupP56N10G1
      oballGroupP56N10G2 oballGroupP56N10G3 oballGroupP56N10G4 oballOutputP56N10,
    nodeChecks_of_five (s := nodeShift 56) rfl oballGroupP56N11G0 oballGroupP56N11G1
      oballGroupP56N11G2 oballGroupP56N11G3 oballGroupP56N11G4 oballOutputP56N11,
    nodeChecks_of_five (s := nodeShift 56) rfl oballGroupP56N12G0 oballGroupP56N12G1
      oballGroupP56N12G2 oballGroupP56N12G3 oballGroupP56N12G4 oballOutputP56N12,
    nodeChecks_of_five (s := nodeShift 56) rfl oballGroupP56N13G0 oballGroupP56N13G1
      oballGroupP56N13G2 oballGroupP56N13G3 oballGroupP56N13G4 oballOutputP56N13,
    nodeChecks_of_five (s := nodeShift 56) rfl oballGroupP56N14G0 oballGroupP56N14G1
      oballGroupP56N14G2 oballGroupP56N14G3 oballGroupP56N14G4 oballOutputP56N14,
    nodeChecks_of_five (s := nodeShift 56) rfl oballGroupP56N15G0 oballGroupP56N15G1
      oballGroupP56N15G2 oballGroupP56N15G3 oballGroupP56N15G4 oballOutputP56N15,
    nodeChecks_of_five (s := nodeShift 56) rfl oballGroupP56N16G0 oballGroupP56N16G1
      oballGroupP56N16G2 oballGroupP56N16G3 oballGroupP56N16G4 oballOutputP56N16,
    nodeChecks_of_five (s := nodeShift 56) rfl oballGroupP56N17G0 oballGroupP56N17G1
      oballGroupP56N17G2 oballGroupP56N17G3 oballGroupP56N17G4 oballOutputP56N17,
    nodeChecks_of_five (s := nodeShift 56) rfl oballGroupP56N18G0 oballGroupP56N18G1
      oballGroupP56N18G2 oballGroupP56N18G3 oballGroupP56N18G4 oballOutputP56N18,
    nodeChecks_of_five (s := nodeShift 56) rfl oballGroupP56N19G0 oballGroupP56N19G1
      oballGroupP56N19G2 oballGroupP56N19G3 oballGroupP56N19G4 oballOutputP56N19,
    nodeChecks_of_five (s := nodeShift 56) rfl oballGroupP56N20G0 oballGroupP56N20G1
      oballGroupP56N20G2 oballGroupP56N20G3 oballGroupP56N20G4 oballOutputP56N20,
    nodeChecks_of_five (s := nodeShift 56) rfl oballGroupP56N21G0 oballGroupP56N21G1
      oballGroupP56N21G2 oballGroupP56N21G3 oballGroupP56N21G4 oballOutputP56N21,
    nodeChecks_of_five (s := nodeShift 56) rfl oballGroupP56N22G0 oballGroupP56N22G1
      oballGroupP56N22G2 oballGroupP56N22G3 oballGroupP56N22G4 oballOutputP56N22,
    nodeChecks_of_five (s := nodeShift 56) rfl oballGroupP56N23G0 oballGroupP56N23G1
      oballGroupP56N23G2 oballGroupP56N23G3 oballGroupP56N23G4 oballOutputP56N23,
    nodeChecks_of_five (s := nodeShift 56) rfl oballGroupP56N24G0 oballGroupP56N24G1
      oballGroupP56N24G2 oballGroupP56N24G3 oballGroupP56N24G4 oballOutputP56N24,
    nodeChecks_of_five (s := nodeShift 56) rfl oballGroupP56N25G0 oballGroupP56N25G1
      oballGroupP56N25G2 oballGroupP56N25G3 oballGroupP56N25G4 oballOutputP56N25,
    nodeChecks_of_five (s := nodeShift 56) rfl oballGroupP56N26G0 oballGroupP56N26G1
      oballGroupP56N26G2 oballGroupP56N26G3 oballGroupP56N26G4 oballOutputP56N26,
    nodeChecks_of_five (s := nodeShift 56) rfl oballGroupP56N27G0 oballGroupP56N27G1
      oballGroupP56N27G2 oballGroupP56N27G3 oballGroupP56N27G4 oballOutputP56N27,
    nodeChecks_of_five (s := nodeShift 56) rfl oballGroupP56N28G0 oballGroupP56N28G1
      oballGroupP56N28G2 oballGroupP56N28G3 oballGroupP56N28G4 oballOutputP56N28,
    nodeChecks_of_five (s := nodeShift 56) rfl oballGroupP56N29G0 oballGroupP56N29G1
      oballGroupP56N29G2 oballGroupP56N29G3 oballGroupP56N29G4 oballOutputP56N29,
    nodeChecks_of_five (s := nodeShift 56) rfl oballGroupP56N30G0 oballGroupP56N30G1
      oballGroupP56N30G2 oballGroupP56N30G3 oballGroupP56N30G4 oballOutputP56N30,
    nodeChecks_of_five (s := nodeShift 56) rfl oballGroupP56N31G0 oballGroupP56N31G1
      oballGroupP56N31G2 oballGroupP56N31G3 oballGroupP56N31G4 oballOutputP56N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `56`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP56G0 : ℕ := kernel_nat% (panelSumNat 56 0 oballPanelOutP56)

/-- The literal of the block `0` of panel `56` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP56G0 :
    (oballPanelSumP56G0 : ℤ) = panelSumInt 56 0 oballPanelOutP56 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `56`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP56G1 : ℕ := kernel_nat% (panelSumNat 56 1 oballPanelOutP56)

/-- The literal of the block `1` of panel `56` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP56G1 :
    (oballPanelSumP56G1 : ℤ) = panelSumInt 56 1 oballPanelOutP56 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `56`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP56G2 : ℕ := kernel_nat% (panelSumNat 56 2 oballPanelOutP56)

/-- The literal of the block `2` of panel `56` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP56G2 :
    (oballPanelSumP56G2 : ℤ) = panelSumInt 56 2 oballPanelOutP56 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `56`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP56G3 : ℕ := kernel_nat% (panelSumNat 56 3 oballPanelOutP56)

/-- The literal of the block `3` of panel `56` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP56G3 :
    (oballPanelSumP56G3 : ℤ) = panelSumInt 56 3 oballPanelOutP56 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `56`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP56G4 : ℕ := kernel_nat% (panelSumNat 56 4 oballPanelOutP56)

/-- The literal of the block `4` of panel `56` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP56G4 :
    (oballPanelSumP56G4 : ℤ) = panelSumInt 56 4 oballPanelOutP56 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `56`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP56 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP56G0, oballPanelSumP56G1, oballPanelSumP56G2, oballPanelSumP56G3,
    oballPanelSumP56G4] g 0

/-- **The sums of the rule on panel `56`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 56` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP56 : ∀ g < 5, (oballPanelSumsP56 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 56 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 56 g fun i hi ↦ (oballPanelChecksP56 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP56G0, oballPanelSumEqP56G1, oballPanelSumEqP56G2,
    oballPanelSumEqP56G3, oballPanelSumEqP56G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
