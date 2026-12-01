/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P20Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P20Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P20Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P20Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P20Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P20Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P20Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P20Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `20`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `20` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP20` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP20` (one example): `NodeChecks 20 i (oballPanelOutP20 i)` for `i < 32`.
* `oballPanelSumP20G<g>`, `oballPanelSumEqP20G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP20`, `oballPanelPairSumP20` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 20` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 20` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP20N<i>G<g>`,
`oballOutputP20N<i>` of the node modules `P20Q0.lean` to `P20Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `20`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP20 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP20N0, oballOutP20N1, oballOutP20N2, oballOutP20N3, oballOutP20N4,
    oballOutP20N5, oballOutP20N6, oballOutP20N7, oballOutP20N8, oballOutP20N9,
    oballOutP20N10, oballOutP20N11, oballOutP20N12, oballOutP20N13, oballOutP20N14,
    oballOutP20N15, oballOutP20N16, oballOutP20N17, oballOutP20N18, oballOutP20N19,
    oballOutP20N20, oballOutP20N21, oballOutP20N22, oballOutP20N23, oballOutP20N24,
    oballOutP20N25, oballOutP20N26, oballOutP20N27, oballOutP20N28, oballOutP20N29,
    oballOutP20N30, oballOutP20N31] i 0

/-- **Every node of panel `20` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP20 : ∀ i < 32, NodeChecks 20 i (oballPanelOutP20 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 20) rfl oballGroupP20N0G0 oballGroupP20N0G1 oballGroupP20N0G2
      oballGroupP20N0G3 oballGroupP20N0G4 oballOutputP20N0,
    nodeChecks_of_five (s := nodeShift 20) rfl oballGroupP20N1G0 oballGroupP20N1G1 oballGroupP20N1G2
      oballGroupP20N1G3 oballGroupP20N1G4 oballOutputP20N1,
    nodeChecks_of_five (s := nodeShift 20) rfl oballGroupP20N2G0 oballGroupP20N2G1 oballGroupP20N2G2
      oballGroupP20N2G3 oballGroupP20N2G4 oballOutputP20N2,
    nodeChecks_of_five (s := nodeShift 20) rfl oballGroupP20N3G0 oballGroupP20N3G1 oballGroupP20N3G2
      oballGroupP20N3G3 oballGroupP20N3G4 oballOutputP20N3,
    nodeChecks_of_five (s := nodeShift 20) rfl oballGroupP20N4G0 oballGroupP20N4G1 oballGroupP20N4G2
      oballGroupP20N4G3 oballGroupP20N4G4 oballOutputP20N4,
    nodeChecks_of_five (s := nodeShift 20) rfl oballGroupP20N5G0 oballGroupP20N5G1 oballGroupP20N5G2
      oballGroupP20N5G3 oballGroupP20N5G4 oballOutputP20N5,
    nodeChecks_of_five (s := nodeShift 20) rfl oballGroupP20N6G0 oballGroupP20N6G1 oballGroupP20N6G2
      oballGroupP20N6G3 oballGroupP20N6G4 oballOutputP20N6,
    nodeChecks_of_five (s := nodeShift 20) rfl oballGroupP20N7G0 oballGroupP20N7G1 oballGroupP20N7G2
      oballGroupP20N7G3 oballGroupP20N7G4 oballOutputP20N7,
    nodeChecks_of_five (s := nodeShift 20) rfl oballGroupP20N8G0 oballGroupP20N8G1 oballGroupP20N8G2
      oballGroupP20N8G3 oballGroupP20N8G4 oballOutputP20N8,
    nodeChecks_of_five (s := nodeShift 20) rfl oballGroupP20N9G0 oballGroupP20N9G1 oballGroupP20N9G2
      oballGroupP20N9G3 oballGroupP20N9G4 oballOutputP20N9,
    nodeChecks_of_five (s := nodeShift 20) rfl oballGroupP20N10G0 oballGroupP20N10G1
      oballGroupP20N10G2 oballGroupP20N10G3 oballGroupP20N10G4 oballOutputP20N10,
    nodeChecks_of_five (s := nodeShift 20) rfl oballGroupP20N11G0 oballGroupP20N11G1
      oballGroupP20N11G2 oballGroupP20N11G3 oballGroupP20N11G4 oballOutputP20N11,
    nodeChecks_of_five (s := nodeShift 20) rfl oballGroupP20N12G0 oballGroupP20N12G1
      oballGroupP20N12G2 oballGroupP20N12G3 oballGroupP20N12G4 oballOutputP20N12,
    nodeChecks_of_five (s := nodeShift 20) rfl oballGroupP20N13G0 oballGroupP20N13G1
      oballGroupP20N13G2 oballGroupP20N13G3 oballGroupP20N13G4 oballOutputP20N13,
    nodeChecks_of_five (s := nodeShift 20) rfl oballGroupP20N14G0 oballGroupP20N14G1
      oballGroupP20N14G2 oballGroupP20N14G3 oballGroupP20N14G4 oballOutputP20N14,
    nodeChecks_of_five (s := nodeShift 20) rfl oballGroupP20N15G0 oballGroupP20N15G1
      oballGroupP20N15G2 oballGroupP20N15G3 oballGroupP20N15G4 oballOutputP20N15,
    nodeChecks_of_five (s := nodeShift 20) rfl oballGroupP20N16G0 oballGroupP20N16G1
      oballGroupP20N16G2 oballGroupP20N16G3 oballGroupP20N16G4 oballOutputP20N16,
    nodeChecks_of_five (s := nodeShift 20) rfl oballGroupP20N17G0 oballGroupP20N17G1
      oballGroupP20N17G2 oballGroupP20N17G3 oballGroupP20N17G4 oballOutputP20N17,
    nodeChecks_of_five (s := nodeShift 20) rfl oballGroupP20N18G0 oballGroupP20N18G1
      oballGroupP20N18G2 oballGroupP20N18G3 oballGroupP20N18G4 oballOutputP20N18,
    nodeChecks_of_five (s := nodeShift 20) rfl oballGroupP20N19G0 oballGroupP20N19G1
      oballGroupP20N19G2 oballGroupP20N19G3 oballGroupP20N19G4 oballOutputP20N19,
    nodeChecks_of_five (s := nodeShift 20) rfl oballGroupP20N20G0 oballGroupP20N20G1
      oballGroupP20N20G2 oballGroupP20N20G3 oballGroupP20N20G4 oballOutputP20N20,
    nodeChecks_of_five (s := nodeShift 20) rfl oballGroupP20N21G0 oballGroupP20N21G1
      oballGroupP20N21G2 oballGroupP20N21G3 oballGroupP20N21G4 oballOutputP20N21,
    nodeChecks_of_five (s := nodeShift 20) rfl oballGroupP20N22G0 oballGroupP20N22G1
      oballGroupP20N22G2 oballGroupP20N22G3 oballGroupP20N22G4 oballOutputP20N22,
    nodeChecks_of_five (s := nodeShift 20) rfl oballGroupP20N23G0 oballGroupP20N23G1
      oballGroupP20N23G2 oballGroupP20N23G3 oballGroupP20N23G4 oballOutputP20N23,
    nodeChecks_of_five (s := nodeShift 20) rfl oballGroupP20N24G0 oballGroupP20N24G1
      oballGroupP20N24G2 oballGroupP20N24G3 oballGroupP20N24G4 oballOutputP20N24,
    nodeChecks_of_five (s := nodeShift 20) rfl oballGroupP20N25G0 oballGroupP20N25G1
      oballGroupP20N25G2 oballGroupP20N25G3 oballGroupP20N25G4 oballOutputP20N25,
    nodeChecks_of_five (s := nodeShift 20) rfl oballGroupP20N26G0 oballGroupP20N26G1
      oballGroupP20N26G2 oballGroupP20N26G3 oballGroupP20N26G4 oballOutputP20N26,
    nodeChecks_of_five (s := nodeShift 20) rfl oballGroupP20N27G0 oballGroupP20N27G1
      oballGroupP20N27G2 oballGroupP20N27G3 oballGroupP20N27G4 oballOutputP20N27,
    nodeChecks_of_five (s := nodeShift 20) rfl oballGroupP20N28G0 oballGroupP20N28G1
      oballGroupP20N28G2 oballGroupP20N28G3 oballGroupP20N28G4 oballOutputP20N28,
    nodeChecks_of_five (s := nodeShift 20) rfl oballGroupP20N29G0 oballGroupP20N29G1
      oballGroupP20N29G2 oballGroupP20N29G3 oballGroupP20N29G4 oballOutputP20N29,
    nodeChecks_of_five (s := nodeShift 20) rfl oballGroupP20N30G0 oballGroupP20N30G1
      oballGroupP20N30G2 oballGroupP20N30G3 oballGroupP20N30G4 oballOutputP20N30,
    nodeChecks_of_five (s := nodeShift 20) rfl oballGroupP20N31G0 oballGroupP20N31G1
      oballGroupP20N31G2 oballGroupP20N31G3 oballGroupP20N31G4 oballOutputP20N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `20`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP20G0 : ℕ := kernel_nat% (panelSumNat 20 0 oballPanelOutP20)

/-- The literal of the block `0` of panel `20` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP20G0 :
    (oballPanelSumP20G0 : ℤ) = panelSumInt 20 0 oballPanelOutP20 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `20`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP20G1 : ℕ := kernel_nat% (panelSumNat 20 1 oballPanelOutP20)

/-- The literal of the block `1` of panel `20` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP20G1 :
    (oballPanelSumP20G1 : ℤ) = panelSumInt 20 1 oballPanelOutP20 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `20`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP20G2 : ℕ := kernel_nat% (panelSumNat 20 2 oballPanelOutP20)

/-- The literal of the block `2` of panel `20` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP20G2 :
    (oballPanelSumP20G2 : ℤ) = panelSumInt 20 2 oballPanelOutP20 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `20`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP20G3 : ℕ := kernel_nat% (panelSumNat 20 3 oballPanelOutP20)

/-- The literal of the block `3` of panel `20` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP20G3 :
    (oballPanelSumP20G3 : ℤ) = panelSumInt 20 3 oballPanelOutP20 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `20`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP20G4 : ℕ := kernel_nat% (panelSumNat 20 4 oballPanelOutP20)

/-- The literal of the block `4` of panel `20` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP20G4 :
    (oballPanelSumP20G4 : ℤ) = panelSumInt 20 4 oballPanelOutP20 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `20`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP20 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP20G0, oballPanelSumP20G1, oballPanelSumP20G2, oballPanelSumP20G3,
    oballPanelSumP20G4] g 0

/-- **The sums of the rule on panel `20`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 20` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP20 : ∀ g < 5, (oballPanelSumsP20 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 20 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 20 g fun i hi ↦ (oballPanelChecksP20 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP20G0, oballPanelSumEqP20G1, oballPanelSumEqP20G2,
    oballPanelSumEqP20G3, oballPanelSumEqP20G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
