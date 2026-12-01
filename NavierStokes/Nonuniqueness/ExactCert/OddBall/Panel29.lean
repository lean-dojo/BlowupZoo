/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P29Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P29Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P29Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P29Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P29Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P29Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P29Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P29Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `29`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `29` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP29` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP29` (one example): `NodeChecks 29 i (oballPanelOutP29 i)` for `i < 32`.
* `oballPanelSumP29G<g>`, `oballPanelSumEqP29G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP29`, `oballPanelPairSumP29` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 29` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 29` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP29N<i>G<g>`,
`oballOutputP29N<i>` of the node modules `P29Q0.lean` to `P29Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `29`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP29 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP29N0, oballOutP29N1, oballOutP29N2, oballOutP29N3, oballOutP29N4,
    oballOutP29N5, oballOutP29N6, oballOutP29N7, oballOutP29N8, oballOutP29N9,
    oballOutP29N10, oballOutP29N11, oballOutP29N12, oballOutP29N13, oballOutP29N14,
    oballOutP29N15, oballOutP29N16, oballOutP29N17, oballOutP29N18, oballOutP29N19,
    oballOutP29N20, oballOutP29N21, oballOutP29N22, oballOutP29N23, oballOutP29N24,
    oballOutP29N25, oballOutP29N26, oballOutP29N27, oballOutP29N28, oballOutP29N29,
    oballOutP29N30, oballOutP29N31] i 0

/-- **Every node of panel `29` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP29 : ∀ i < 32, NodeChecks 29 i (oballPanelOutP29 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 29) rfl oballGroupP29N0G0 oballGroupP29N0G1 oballGroupP29N0G2
      oballGroupP29N0G3 oballGroupP29N0G4 oballOutputP29N0,
    nodeChecks_of_five (s := nodeShift 29) rfl oballGroupP29N1G0 oballGroupP29N1G1 oballGroupP29N1G2
      oballGroupP29N1G3 oballGroupP29N1G4 oballOutputP29N1,
    nodeChecks_of_five (s := nodeShift 29) rfl oballGroupP29N2G0 oballGroupP29N2G1 oballGroupP29N2G2
      oballGroupP29N2G3 oballGroupP29N2G4 oballOutputP29N2,
    nodeChecks_of_five (s := nodeShift 29) rfl oballGroupP29N3G0 oballGroupP29N3G1 oballGroupP29N3G2
      oballGroupP29N3G3 oballGroupP29N3G4 oballOutputP29N3,
    nodeChecks_of_five (s := nodeShift 29) rfl oballGroupP29N4G0 oballGroupP29N4G1 oballGroupP29N4G2
      oballGroupP29N4G3 oballGroupP29N4G4 oballOutputP29N4,
    nodeChecks_of_five (s := nodeShift 29) rfl oballGroupP29N5G0 oballGroupP29N5G1 oballGroupP29N5G2
      oballGroupP29N5G3 oballGroupP29N5G4 oballOutputP29N5,
    nodeChecks_of_five (s := nodeShift 29) rfl oballGroupP29N6G0 oballGroupP29N6G1 oballGroupP29N6G2
      oballGroupP29N6G3 oballGroupP29N6G4 oballOutputP29N6,
    nodeChecks_of_five (s := nodeShift 29) rfl oballGroupP29N7G0 oballGroupP29N7G1 oballGroupP29N7G2
      oballGroupP29N7G3 oballGroupP29N7G4 oballOutputP29N7,
    nodeChecks_of_five (s := nodeShift 29) rfl oballGroupP29N8G0 oballGroupP29N8G1 oballGroupP29N8G2
      oballGroupP29N8G3 oballGroupP29N8G4 oballOutputP29N8,
    nodeChecks_of_five (s := nodeShift 29) rfl oballGroupP29N9G0 oballGroupP29N9G1 oballGroupP29N9G2
      oballGroupP29N9G3 oballGroupP29N9G4 oballOutputP29N9,
    nodeChecks_of_five (s := nodeShift 29) rfl oballGroupP29N10G0 oballGroupP29N10G1
      oballGroupP29N10G2 oballGroupP29N10G3 oballGroupP29N10G4 oballOutputP29N10,
    nodeChecks_of_five (s := nodeShift 29) rfl oballGroupP29N11G0 oballGroupP29N11G1
      oballGroupP29N11G2 oballGroupP29N11G3 oballGroupP29N11G4 oballOutputP29N11,
    nodeChecks_of_five (s := nodeShift 29) rfl oballGroupP29N12G0 oballGroupP29N12G1
      oballGroupP29N12G2 oballGroupP29N12G3 oballGroupP29N12G4 oballOutputP29N12,
    nodeChecks_of_five (s := nodeShift 29) rfl oballGroupP29N13G0 oballGroupP29N13G1
      oballGroupP29N13G2 oballGroupP29N13G3 oballGroupP29N13G4 oballOutputP29N13,
    nodeChecks_of_five (s := nodeShift 29) rfl oballGroupP29N14G0 oballGroupP29N14G1
      oballGroupP29N14G2 oballGroupP29N14G3 oballGroupP29N14G4 oballOutputP29N14,
    nodeChecks_of_five (s := nodeShift 29) rfl oballGroupP29N15G0 oballGroupP29N15G1
      oballGroupP29N15G2 oballGroupP29N15G3 oballGroupP29N15G4 oballOutputP29N15,
    nodeChecks_of_five (s := nodeShift 29) rfl oballGroupP29N16G0 oballGroupP29N16G1
      oballGroupP29N16G2 oballGroupP29N16G3 oballGroupP29N16G4 oballOutputP29N16,
    nodeChecks_of_five (s := nodeShift 29) rfl oballGroupP29N17G0 oballGroupP29N17G1
      oballGroupP29N17G2 oballGroupP29N17G3 oballGroupP29N17G4 oballOutputP29N17,
    nodeChecks_of_five (s := nodeShift 29) rfl oballGroupP29N18G0 oballGroupP29N18G1
      oballGroupP29N18G2 oballGroupP29N18G3 oballGroupP29N18G4 oballOutputP29N18,
    nodeChecks_of_five (s := nodeShift 29) rfl oballGroupP29N19G0 oballGroupP29N19G1
      oballGroupP29N19G2 oballGroupP29N19G3 oballGroupP29N19G4 oballOutputP29N19,
    nodeChecks_of_five (s := nodeShift 29) rfl oballGroupP29N20G0 oballGroupP29N20G1
      oballGroupP29N20G2 oballGroupP29N20G3 oballGroupP29N20G4 oballOutputP29N20,
    nodeChecks_of_five (s := nodeShift 29) rfl oballGroupP29N21G0 oballGroupP29N21G1
      oballGroupP29N21G2 oballGroupP29N21G3 oballGroupP29N21G4 oballOutputP29N21,
    nodeChecks_of_five (s := nodeShift 29) rfl oballGroupP29N22G0 oballGroupP29N22G1
      oballGroupP29N22G2 oballGroupP29N22G3 oballGroupP29N22G4 oballOutputP29N22,
    nodeChecks_of_five (s := nodeShift 29) rfl oballGroupP29N23G0 oballGroupP29N23G1
      oballGroupP29N23G2 oballGroupP29N23G3 oballGroupP29N23G4 oballOutputP29N23,
    nodeChecks_of_five (s := nodeShift 29) rfl oballGroupP29N24G0 oballGroupP29N24G1
      oballGroupP29N24G2 oballGroupP29N24G3 oballGroupP29N24G4 oballOutputP29N24,
    nodeChecks_of_five (s := nodeShift 29) rfl oballGroupP29N25G0 oballGroupP29N25G1
      oballGroupP29N25G2 oballGroupP29N25G3 oballGroupP29N25G4 oballOutputP29N25,
    nodeChecks_of_five (s := nodeShift 29) rfl oballGroupP29N26G0 oballGroupP29N26G1
      oballGroupP29N26G2 oballGroupP29N26G3 oballGroupP29N26G4 oballOutputP29N26,
    nodeChecks_of_five (s := nodeShift 29) rfl oballGroupP29N27G0 oballGroupP29N27G1
      oballGroupP29N27G2 oballGroupP29N27G3 oballGroupP29N27G4 oballOutputP29N27,
    nodeChecks_of_five (s := nodeShift 29) rfl oballGroupP29N28G0 oballGroupP29N28G1
      oballGroupP29N28G2 oballGroupP29N28G3 oballGroupP29N28G4 oballOutputP29N28,
    nodeChecks_of_five (s := nodeShift 29) rfl oballGroupP29N29G0 oballGroupP29N29G1
      oballGroupP29N29G2 oballGroupP29N29G3 oballGroupP29N29G4 oballOutputP29N29,
    nodeChecks_of_five (s := nodeShift 29) rfl oballGroupP29N30G0 oballGroupP29N30G1
      oballGroupP29N30G2 oballGroupP29N30G3 oballGroupP29N30G4 oballOutputP29N30,
    nodeChecks_of_five (s := nodeShift 29) rfl oballGroupP29N31G0 oballGroupP29N31G1
      oballGroupP29N31G2 oballGroupP29N31G3 oballGroupP29N31G4 oballOutputP29N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `29`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP29G0 : ℕ := kernel_nat% (panelSumNat 29 0 oballPanelOutP29)

/-- The literal of the block `0` of panel `29` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP29G0 :
    (oballPanelSumP29G0 : ℤ) = panelSumInt 29 0 oballPanelOutP29 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `29`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP29G1 : ℕ := kernel_nat% (panelSumNat 29 1 oballPanelOutP29)

/-- The literal of the block `1` of panel `29` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP29G1 :
    (oballPanelSumP29G1 : ℤ) = panelSumInt 29 1 oballPanelOutP29 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `29`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP29G2 : ℕ := kernel_nat% (panelSumNat 29 2 oballPanelOutP29)

/-- The literal of the block `2` of panel `29` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP29G2 :
    (oballPanelSumP29G2 : ℤ) = panelSumInt 29 2 oballPanelOutP29 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `29`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP29G3 : ℕ := kernel_nat% (panelSumNat 29 3 oballPanelOutP29)

/-- The literal of the block `3` of panel `29` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP29G3 :
    (oballPanelSumP29G3 : ℤ) = panelSumInt 29 3 oballPanelOutP29 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `29`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP29G4 : ℕ := kernel_nat% (panelSumNat 29 4 oballPanelOutP29)

/-- The literal of the block `4` of panel `29` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP29G4 :
    (oballPanelSumP29G4 : ℤ) = panelSumInt 29 4 oballPanelOutP29 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `29`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP29 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP29G0, oballPanelSumP29G1, oballPanelSumP29G2, oballPanelSumP29G3,
    oballPanelSumP29G4] g 0

/-- **The sums of the rule on panel `29`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 29` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP29 : ∀ g < 5, (oballPanelSumsP29 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 29 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 29 g fun i hi ↦ (oballPanelChecksP29 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP29G0, oballPanelSumEqP29G1, oballPanelSumEqP29G2,
    oballPanelSumEqP29G3, oballPanelSumEqP29G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
