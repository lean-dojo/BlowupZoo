/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P16Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P16Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P16Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P16Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P16Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P16Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P16Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P16Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `16`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `16` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP16` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP16` (one example): `NodeChecks 16 i (oballPanelOutP16 i)` for `i < 32`.
* `oballPanelSumP16G<g>`, `oballPanelSumEqP16G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP16`, `oballPanelPairSumP16` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 16` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 16` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP16N<i>G<g>`,
`oballOutputP16N<i>` of the node modules `P16Q0.lean` to `P16Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `16`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP16 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP16N0, oballOutP16N1, oballOutP16N2, oballOutP16N3, oballOutP16N4,
    oballOutP16N5, oballOutP16N6, oballOutP16N7, oballOutP16N8, oballOutP16N9,
    oballOutP16N10, oballOutP16N11, oballOutP16N12, oballOutP16N13, oballOutP16N14,
    oballOutP16N15, oballOutP16N16, oballOutP16N17, oballOutP16N18, oballOutP16N19,
    oballOutP16N20, oballOutP16N21, oballOutP16N22, oballOutP16N23, oballOutP16N24,
    oballOutP16N25, oballOutP16N26, oballOutP16N27, oballOutP16N28, oballOutP16N29,
    oballOutP16N30, oballOutP16N31] i 0

/-- **Every node of panel `16` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP16 : ∀ i < 32, NodeChecks 16 i (oballPanelOutP16 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 16) rfl oballGroupP16N0G0 oballGroupP16N0G1 oballGroupP16N0G2
      oballGroupP16N0G3 oballGroupP16N0G4 oballOutputP16N0,
    nodeChecks_of_five (s := nodeShift 16) rfl oballGroupP16N1G0 oballGroupP16N1G1 oballGroupP16N1G2
      oballGroupP16N1G3 oballGroupP16N1G4 oballOutputP16N1,
    nodeChecks_of_five (s := nodeShift 16) rfl oballGroupP16N2G0 oballGroupP16N2G1 oballGroupP16N2G2
      oballGroupP16N2G3 oballGroupP16N2G4 oballOutputP16N2,
    nodeChecks_of_five (s := nodeShift 16) rfl oballGroupP16N3G0 oballGroupP16N3G1 oballGroupP16N3G2
      oballGroupP16N3G3 oballGroupP16N3G4 oballOutputP16N3,
    nodeChecks_of_five (s := nodeShift 16) rfl oballGroupP16N4G0 oballGroupP16N4G1 oballGroupP16N4G2
      oballGroupP16N4G3 oballGroupP16N4G4 oballOutputP16N4,
    nodeChecks_of_five (s := nodeShift 16) rfl oballGroupP16N5G0 oballGroupP16N5G1 oballGroupP16N5G2
      oballGroupP16N5G3 oballGroupP16N5G4 oballOutputP16N5,
    nodeChecks_of_five (s := nodeShift 16) rfl oballGroupP16N6G0 oballGroupP16N6G1 oballGroupP16N6G2
      oballGroupP16N6G3 oballGroupP16N6G4 oballOutputP16N6,
    nodeChecks_of_five (s := nodeShift 16) rfl oballGroupP16N7G0 oballGroupP16N7G1 oballGroupP16N7G2
      oballGroupP16N7G3 oballGroupP16N7G4 oballOutputP16N7,
    nodeChecks_of_five (s := nodeShift 16) rfl oballGroupP16N8G0 oballGroupP16N8G1 oballGroupP16N8G2
      oballGroupP16N8G3 oballGroupP16N8G4 oballOutputP16N8,
    nodeChecks_of_five (s := nodeShift 16) rfl oballGroupP16N9G0 oballGroupP16N9G1 oballGroupP16N9G2
      oballGroupP16N9G3 oballGroupP16N9G4 oballOutputP16N9,
    nodeChecks_of_five (s := nodeShift 16) rfl oballGroupP16N10G0 oballGroupP16N10G1
      oballGroupP16N10G2 oballGroupP16N10G3 oballGroupP16N10G4 oballOutputP16N10,
    nodeChecks_of_five (s := nodeShift 16) rfl oballGroupP16N11G0 oballGroupP16N11G1
      oballGroupP16N11G2 oballGroupP16N11G3 oballGroupP16N11G4 oballOutputP16N11,
    nodeChecks_of_five (s := nodeShift 16) rfl oballGroupP16N12G0 oballGroupP16N12G1
      oballGroupP16N12G2 oballGroupP16N12G3 oballGroupP16N12G4 oballOutputP16N12,
    nodeChecks_of_five (s := nodeShift 16) rfl oballGroupP16N13G0 oballGroupP16N13G1
      oballGroupP16N13G2 oballGroupP16N13G3 oballGroupP16N13G4 oballOutputP16N13,
    nodeChecks_of_five (s := nodeShift 16) rfl oballGroupP16N14G0 oballGroupP16N14G1
      oballGroupP16N14G2 oballGroupP16N14G3 oballGroupP16N14G4 oballOutputP16N14,
    nodeChecks_of_five (s := nodeShift 16) rfl oballGroupP16N15G0 oballGroupP16N15G1
      oballGroupP16N15G2 oballGroupP16N15G3 oballGroupP16N15G4 oballOutputP16N15,
    nodeChecks_of_five (s := nodeShift 16) rfl oballGroupP16N16G0 oballGroupP16N16G1
      oballGroupP16N16G2 oballGroupP16N16G3 oballGroupP16N16G4 oballOutputP16N16,
    nodeChecks_of_five (s := nodeShift 16) rfl oballGroupP16N17G0 oballGroupP16N17G1
      oballGroupP16N17G2 oballGroupP16N17G3 oballGroupP16N17G4 oballOutputP16N17,
    nodeChecks_of_five (s := nodeShift 16) rfl oballGroupP16N18G0 oballGroupP16N18G1
      oballGroupP16N18G2 oballGroupP16N18G3 oballGroupP16N18G4 oballOutputP16N18,
    nodeChecks_of_five (s := nodeShift 16) rfl oballGroupP16N19G0 oballGroupP16N19G1
      oballGroupP16N19G2 oballGroupP16N19G3 oballGroupP16N19G4 oballOutputP16N19,
    nodeChecks_of_five (s := nodeShift 16) rfl oballGroupP16N20G0 oballGroupP16N20G1
      oballGroupP16N20G2 oballGroupP16N20G3 oballGroupP16N20G4 oballOutputP16N20,
    nodeChecks_of_five (s := nodeShift 16) rfl oballGroupP16N21G0 oballGroupP16N21G1
      oballGroupP16N21G2 oballGroupP16N21G3 oballGroupP16N21G4 oballOutputP16N21,
    nodeChecks_of_five (s := nodeShift 16) rfl oballGroupP16N22G0 oballGroupP16N22G1
      oballGroupP16N22G2 oballGroupP16N22G3 oballGroupP16N22G4 oballOutputP16N22,
    nodeChecks_of_five (s := nodeShift 16) rfl oballGroupP16N23G0 oballGroupP16N23G1
      oballGroupP16N23G2 oballGroupP16N23G3 oballGroupP16N23G4 oballOutputP16N23,
    nodeChecks_of_five (s := nodeShift 16) rfl oballGroupP16N24G0 oballGroupP16N24G1
      oballGroupP16N24G2 oballGroupP16N24G3 oballGroupP16N24G4 oballOutputP16N24,
    nodeChecks_of_five (s := nodeShift 16) rfl oballGroupP16N25G0 oballGroupP16N25G1
      oballGroupP16N25G2 oballGroupP16N25G3 oballGroupP16N25G4 oballOutputP16N25,
    nodeChecks_of_five (s := nodeShift 16) rfl oballGroupP16N26G0 oballGroupP16N26G1
      oballGroupP16N26G2 oballGroupP16N26G3 oballGroupP16N26G4 oballOutputP16N26,
    nodeChecks_of_five (s := nodeShift 16) rfl oballGroupP16N27G0 oballGroupP16N27G1
      oballGroupP16N27G2 oballGroupP16N27G3 oballGroupP16N27G4 oballOutputP16N27,
    nodeChecks_of_five (s := nodeShift 16) rfl oballGroupP16N28G0 oballGroupP16N28G1
      oballGroupP16N28G2 oballGroupP16N28G3 oballGroupP16N28G4 oballOutputP16N28,
    nodeChecks_of_five (s := nodeShift 16) rfl oballGroupP16N29G0 oballGroupP16N29G1
      oballGroupP16N29G2 oballGroupP16N29G3 oballGroupP16N29G4 oballOutputP16N29,
    nodeChecks_of_five (s := nodeShift 16) rfl oballGroupP16N30G0 oballGroupP16N30G1
      oballGroupP16N30G2 oballGroupP16N30G3 oballGroupP16N30G4 oballOutputP16N30,
    nodeChecks_of_five (s := nodeShift 16) rfl oballGroupP16N31G0 oballGroupP16N31G1
      oballGroupP16N31G2 oballGroupP16N31G3 oballGroupP16N31G4 oballOutputP16N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `16`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP16G0 : ℕ := kernel_nat% (panelSumNat 16 0 oballPanelOutP16)

/-- The literal of the block `0` of panel `16` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP16G0 :
    (oballPanelSumP16G0 : ℤ) = panelSumInt 16 0 oballPanelOutP16 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `16`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP16G1 : ℕ := kernel_nat% (panelSumNat 16 1 oballPanelOutP16)

/-- The literal of the block `1` of panel `16` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP16G1 :
    (oballPanelSumP16G1 : ℤ) = panelSumInt 16 1 oballPanelOutP16 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `16`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP16G2 : ℕ := kernel_nat% (panelSumNat 16 2 oballPanelOutP16)

/-- The literal of the block `2` of panel `16` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP16G2 :
    (oballPanelSumP16G2 : ℤ) = panelSumInt 16 2 oballPanelOutP16 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `16`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP16G3 : ℕ := kernel_nat% (panelSumNat 16 3 oballPanelOutP16)

/-- The literal of the block `3` of panel `16` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP16G3 :
    (oballPanelSumP16G3 : ℤ) = panelSumInt 16 3 oballPanelOutP16 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `16`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP16G4 : ℕ := kernel_nat% (panelSumNat 16 4 oballPanelOutP16)

/-- The literal of the block `4` of panel `16` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP16G4 :
    (oballPanelSumP16G4 : ℤ) = panelSumInt 16 4 oballPanelOutP16 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `16`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP16 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP16G0, oballPanelSumP16G1, oballPanelSumP16G2, oballPanelSumP16G3,
    oballPanelSumP16G4] g 0

/-- **The sums of the rule on panel `16`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 16` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP16 : ∀ g < 5, (oballPanelSumsP16 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 16 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 16 g fun i hi ↦ (oballPanelChecksP16 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP16G0, oballPanelSumEqP16G1, oballPanelSumEqP16G2,
    oballPanelSumEqP16G3, oballPanelSumEqP16G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
