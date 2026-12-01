/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P28Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P28Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P28Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P28Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P28Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P28Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P28Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P28Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `28`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `28` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP28` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP28` (one example): `NodeChecks 28 i (oballPanelOutP28 i)` for `i < 32`.
* `oballPanelSumP28G<g>`, `oballPanelSumEqP28G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP28`, `oballPanelPairSumP28` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 28` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 28` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP28N<i>G<g>`,
`oballOutputP28N<i>` of the node modules `P28Q0.lean` to `P28Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `28`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP28 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP28N0, oballOutP28N1, oballOutP28N2, oballOutP28N3, oballOutP28N4,
    oballOutP28N5, oballOutP28N6, oballOutP28N7, oballOutP28N8, oballOutP28N9,
    oballOutP28N10, oballOutP28N11, oballOutP28N12, oballOutP28N13, oballOutP28N14,
    oballOutP28N15, oballOutP28N16, oballOutP28N17, oballOutP28N18, oballOutP28N19,
    oballOutP28N20, oballOutP28N21, oballOutP28N22, oballOutP28N23, oballOutP28N24,
    oballOutP28N25, oballOutP28N26, oballOutP28N27, oballOutP28N28, oballOutP28N29,
    oballOutP28N30, oballOutP28N31] i 0

/-- **Every node of panel `28` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP28 : ∀ i < 32, NodeChecks 28 i (oballPanelOutP28 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 28) rfl oballGroupP28N0G0 oballGroupP28N0G1 oballGroupP28N0G2
      oballGroupP28N0G3 oballGroupP28N0G4 oballOutputP28N0,
    nodeChecks_of_five (s := nodeShift 28) rfl oballGroupP28N1G0 oballGroupP28N1G1 oballGroupP28N1G2
      oballGroupP28N1G3 oballGroupP28N1G4 oballOutputP28N1,
    nodeChecks_of_five (s := nodeShift 28) rfl oballGroupP28N2G0 oballGroupP28N2G1 oballGroupP28N2G2
      oballGroupP28N2G3 oballGroupP28N2G4 oballOutputP28N2,
    nodeChecks_of_five (s := nodeShift 28) rfl oballGroupP28N3G0 oballGroupP28N3G1 oballGroupP28N3G2
      oballGroupP28N3G3 oballGroupP28N3G4 oballOutputP28N3,
    nodeChecks_of_five (s := nodeShift 28) rfl oballGroupP28N4G0 oballGroupP28N4G1 oballGroupP28N4G2
      oballGroupP28N4G3 oballGroupP28N4G4 oballOutputP28N4,
    nodeChecks_of_five (s := nodeShift 28) rfl oballGroupP28N5G0 oballGroupP28N5G1 oballGroupP28N5G2
      oballGroupP28N5G3 oballGroupP28N5G4 oballOutputP28N5,
    nodeChecks_of_five (s := nodeShift 28) rfl oballGroupP28N6G0 oballGroupP28N6G1 oballGroupP28N6G2
      oballGroupP28N6G3 oballGroupP28N6G4 oballOutputP28N6,
    nodeChecks_of_five (s := nodeShift 28) rfl oballGroupP28N7G0 oballGroupP28N7G1 oballGroupP28N7G2
      oballGroupP28N7G3 oballGroupP28N7G4 oballOutputP28N7,
    nodeChecks_of_five (s := nodeShift 28) rfl oballGroupP28N8G0 oballGroupP28N8G1 oballGroupP28N8G2
      oballGroupP28N8G3 oballGroupP28N8G4 oballOutputP28N8,
    nodeChecks_of_five (s := nodeShift 28) rfl oballGroupP28N9G0 oballGroupP28N9G1 oballGroupP28N9G2
      oballGroupP28N9G3 oballGroupP28N9G4 oballOutputP28N9,
    nodeChecks_of_five (s := nodeShift 28) rfl oballGroupP28N10G0 oballGroupP28N10G1
      oballGroupP28N10G2 oballGroupP28N10G3 oballGroupP28N10G4 oballOutputP28N10,
    nodeChecks_of_five (s := nodeShift 28) rfl oballGroupP28N11G0 oballGroupP28N11G1
      oballGroupP28N11G2 oballGroupP28N11G3 oballGroupP28N11G4 oballOutputP28N11,
    nodeChecks_of_five (s := nodeShift 28) rfl oballGroupP28N12G0 oballGroupP28N12G1
      oballGroupP28N12G2 oballGroupP28N12G3 oballGroupP28N12G4 oballOutputP28N12,
    nodeChecks_of_five (s := nodeShift 28) rfl oballGroupP28N13G0 oballGroupP28N13G1
      oballGroupP28N13G2 oballGroupP28N13G3 oballGroupP28N13G4 oballOutputP28N13,
    nodeChecks_of_five (s := nodeShift 28) rfl oballGroupP28N14G0 oballGroupP28N14G1
      oballGroupP28N14G2 oballGroupP28N14G3 oballGroupP28N14G4 oballOutputP28N14,
    nodeChecks_of_five (s := nodeShift 28) rfl oballGroupP28N15G0 oballGroupP28N15G1
      oballGroupP28N15G2 oballGroupP28N15G3 oballGroupP28N15G4 oballOutputP28N15,
    nodeChecks_of_five (s := nodeShift 28) rfl oballGroupP28N16G0 oballGroupP28N16G1
      oballGroupP28N16G2 oballGroupP28N16G3 oballGroupP28N16G4 oballOutputP28N16,
    nodeChecks_of_five (s := nodeShift 28) rfl oballGroupP28N17G0 oballGroupP28N17G1
      oballGroupP28N17G2 oballGroupP28N17G3 oballGroupP28N17G4 oballOutputP28N17,
    nodeChecks_of_five (s := nodeShift 28) rfl oballGroupP28N18G0 oballGroupP28N18G1
      oballGroupP28N18G2 oballGroupP28N18G3 oballGroupP28N18G4 oballOutputP28N18,
    nodeChecks_of_five (s := nodeShift 28) rfl oballGroupP28N19G0 oballGroupP28N19G1
      oballGroupP28N19G2 oballGroupP28N19G3 oballGroupP28N19G4 oballOutputP28N19,
    nodeChecks_of_five (s := nodeShift 28) rfl oballGroupP28N20G0 oballGroupP28N20G1
      oballGroupP28N20G2 oballGroupP28N20G3 oballGroupP28N20G4 oballOutputP28N20,
    nodeChecks_of_five (s := nodeShift 28) rfl oballGroupP28N21G0 oballGroupP28N21G1
      oballGroupP28N21G2 oballGroupP28N21G3 oballGroupP28N21G4 oballOutputP28N21,
    nodeChecks_of_five (s := nodeShift 28) rfl oballGroupP28N22G0 oballGroupP28N22G1
      oballGroupP28N22G2 oballGroupP28N22G3 oballGroupP28N22G4 oballOutputP28N22,
    nodeChecks_of_five (s := nodeShift 28) rfl oballGroupP28N23G0 oballGroupP28N23G1
      oballGroupP28N23G2 oballGroupP28N23G3 oballGroupP28N23G4 oballOutputP28N23,
    nodeChecks_of_five (s := nodeShift 28) rfl oballGroupP28N24G0 oballGroupP28N24G1
      oballGroupP28N24G2 oballGroupP28N24G3 oballGroupP28N24G4 oballOutputP28N24,
    nodeChecks_of_five (s := nodeShift 28) rfl oballGroupP28N25G0 oballGroupP28N25G1
      oballGroupP28N25G2 oballGroupP28N25G3 oballGroupP28N25G4 oballOutputP28N25,
    nodeChecks_of_five (s := nodeShift 28) rfl oballGroupP28N26G0 oballGroupP28N26G1
      oballGroupP28N26G2 oballGroupP28N26G3 oballGroupP28N26G4 oballOutputP28N26,
    nodeChecks_of_five (s := nodeShift 28) rfl oballGroupP28N27G0 oballGroupP28N27G1
      oballGroupP28N27G2 oballGroupP28N27G3 oballGroupP28N27G4 oballOutputP28N27,
    nodeChecks_of_five (s := nodeShift 28) rfl oballGroupP28N28G0 oballGroupP28N28G1
      oballGroupP28N28G2 oballGroupP28N28G3 oballGroupP28N28G4 oballOutputP28N28,
    nodeChecks_of_five (s := nodeShift 28) rfl oballGroupP28N29G0 oballGroupP28N29G1
      oballGroupP28N29G2 oballGroupP28N29G3 oballGroupP28N29G4 oballOutputP28N29,
    nodeChecks_of_five (s := nodeShift 28) rfl oballGroupP28N30G0 oballGroupP28N30G1
      oballGroupP28N30G2 oballGroupP28N30G3 oballGroupP28N30G4 oballOutputP28N30,
    nodeChecks_of_five (s := nodeShift 28) rfl oballGroupP28N31G0 oballGroupP28N31G1
      oballGroupP28N31G2 oballGroupP28N31G3 oballGroupP28N31G4 oballOutputP28N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `28`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP28G0 : ℕ := kernel_nat% (panelSumNat 28 0 oballPanelOutP28)

/-- The literal of the block `0` of panel `28` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP28G0 :
    (oballPanelSumP28G0 : ℤ) = panelSumInt 28 0 oballPanelOutP28 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `28`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP28G1 : ℕ := kernel_nat% (panelSumNat 28 1 oballPanelOutP28)

/-- The literal of the block `1` of panel `28` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP28G1 :
    (oballPanelSumP28G1 : ℤ) = panelSumInt 28 1 oballPanelOutP28 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `28`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP28G2 : ℕ := kernel_nat% (panelSumNat 28 2 oballPanelOutP28)

/-- The literal of the block `2` of panel `28` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP28G2 :
    (oballPanelSumP28G2 : ℤ) = panelSumInt 28 2 oballPanelOutP28 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `28`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP28G3 : ℕ := kernel_nat% (panelSumNat 28 3 oballPanelOutP28)

/-- The literal of the block `3` of panel `28` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP28G3 :
    (oballPanelSumP28G3 : ℤ) = panelSumInt 28 3 oballPanelOutP28 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `28`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP28G4 : ℕ := kernel_nat% (panelSumNat 28 4 oballPanelOutP28)

/-- The literal of the block `4` of panel `28` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP28G4 :
    (oballPanelSumP28G4 : ℤ) = panelSumInt 28 4 oballPanelOutP28 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `28`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP28 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP28G0, oballPanelSumP28G1, oballPanelSumP28G2, oballPanelSumP28G3,
    oballPanelSumP28G4] g 0

/-- **The sums of the rule on panel `28`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 28` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP28 : ∀ g < 5, (oballPanelSumsP28 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 28 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 28 g fun i hi ↦ (oballPanelChecksP28 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP28G0, oballPanelSumEqP28G1, oballPanelSumEqP28G2,
    oballPanelSumEqP28G3, oballPanelSumEqP28G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
