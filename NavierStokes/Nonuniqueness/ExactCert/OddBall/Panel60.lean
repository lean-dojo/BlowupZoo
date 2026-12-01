/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P60Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P60Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P60Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P60Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P60Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P60Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P60Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P60Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `60`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `60` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP60` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP60` (one example): `NodeChecks 60 i (oballPanelOutP60 i)` for `i < 32`.
* `oballPanelSumP60G<g>`, `oballPanelSumEqP60G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP60`, `oballPanelPairSumP60` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 60` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 60` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP60N<i>G<g>`,
`oballOutputP60N<i>` of the node modules `P60Q0.lean` to `P60Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `60`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP60 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP60N0, oballOutP60N1, oballOutP60N2, oballOutP60N3, oballOutP60N4,
    oballOutP60N5, oballOutP60N6, oballOutP60N7, oballOutP60N8, oballOutP60N9,
    oballOutP60N10, oballOutP60N11, oballOutP60N12, oballOutP60N13, oballOutP60N14,
    oballOutP60N15, oballOutP60N16, oballOutP60N17, oballOutP60N18, oballOutP60N19,
    oballOutP60N20, oballOutP60N21, oballOutP60N22, oballOutP60N23, oballOutP60N24,
    oballOutP60N25, oballOutP60N26, oballOutP60N27, oballOutP60N28, oballOutP60N29,
    oballOutP60N30, oballOutP60N31] i 0

/-- **Every node of panel `60` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP60 : ∀ i < 32, NodeChecks 60 i (oballPanelOutP60 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 60) rfl oballGroupP60N0G0 oballGroupP60N0G1 oballGroupP60N0G2
      oballGroupP60N0G3 oballGroupP60N0G4 oballOutputP60N0,
    nodeChecks_of_five (s := nodeShift 60) rfl oballGroupP60N1G0 oballGroupP60N1G1 oballGroupP60N1G2
      oballGroupP60N1G3 oballGroupP60N1G4 oballOutputP60N1,
    nodeChecks_of_five (s := nodeShift 60) rfl oballGroupP60N2G0 oballGroupP60N2G1 oballGroupP60N2G2
      oballGroupP60N2G3 oballGroupP60N2G4 oballOutputP60N2,
    nodeChecks_of_five (s := nodeShift 60) rfl oballGroupP60N3G0 oballGroupP60N3G1 oballGroupP60N3G2
      oballGroupP60N3G3 oballGroupP60N3G4 oballOutputP60N3,
    nodeChecks_of_five (s := nodeShift 60) rfl oballGroupP60N4G0 oballGroupP60N4G1 oballGroupP60N4G2
      oballGroupP60N4G3 oballGroupP60N4G4 oballOutputP60N4,
    nodeChecks_of_five (s := nodeShift 60) rfl oballGroupP60N5G0 oballGroupP60N5G1 oballGroupP60N5G2
      oballGroupP60N5G3 oballGroupP60N5G4 oballOutputP60N5,
    nodeChecks_of_five (s := nodeShift 60) rfl oballGroupP60N6G0 oballGroupP60N6G1 oballGroupP60N6G2
      oballGroupP60N6G3 oballGroupP60N6G4 oballOutputP60N6,
    nodeChecks_of_five (s := nodeShift 60) rfl oballGroupP60N7G0 oballGroupP60N7G1 oballGroupP60N7G2
      oballGroupP60N7G3 oballGroupP60N7G4 oballOutputP60N7,
    nodeChecks_of_five (s := nodeShift 60) rfl oballGroupP60N8G0 oballGroupP60N8G1 oballGroupP60N8G2
      oballGroupP60N8G3 oballGroupP60N8G4 oballOutputP60N8,
    nodeChecks_of_five (s := nodeShift 60) rfl oballGroupP60N9G0 oballGroupP60N9G1 oballGroupP60N9G2
      oballGroupP60N9G3 oballGroupP60N9G4 oballOutputP60N9,
    nodeChecks_of_five (s := nodeShift 60) rfl oballGroupP60N10G0 oballGroupP60N10G1
      oballGroupP60N10G2 oballGroupP60N10G3 oballGroupP60N10G4 oballOutputP60N10,
    nodeChecks_of_five (s := nodeShift 60) rfl oballGroupP60N11G0 oballGroupP60N11G1
      oballGroupP60N11G2 oballGroupP60N11G3 oballGroupP60N11G4 oballOutputP60N11,
    nodeChecks_of_five (s := nodeShift 60) rfl oballGroupP60N12G0 oballGroupP60N12G1
      oballGroupP60N12G2 oballGroupP60N12G3 oballGroupP60N12G4 oballOutputP60N12,
    nodeChecks_of_five (s := nodeShift 60) rfl oballGroupP60N13G0 oballGroupP60N13G1
      oballGroupP60N13G2 oballGroupP60N13G3 oballGroupP60N13G4 oballOutputP60N13,
    nodeChecks_of_five (s := nodeShift 60) rfl oballGroupP60N14G0 oballGroupP60N14G1
      oballGroupP60N14G2 oballGroupP60N14G3 oballGroupP60N14G4 oballOutputP60N14,
    nodeChecks_of_five (s := nodeShift 60) rfl oballGroupP60N15G0 oballGroupP60N15G1
      oballGroupP60N15G2 oballGroupP60N15G3 oballGroupP60N15G4 oballOutputP60N15,
    nodeChecks_of_five (s := nodeShift 60) rfl oballGroupP60N16G0 oballGroupP60N16G1
      oballGroupP60N16G2 oballGroupP60N16G3 oballGroupP60N16G4 oballOutputP60N16,
    nodeChecks_of_five (s := nodeShift 60) rfl oballGroupP60N17G0 oballGroupP60N17G1
      oballGroupP60N17G2 oballGroupP60N17G3 oballGroupP60N17G4 oballOutputP60N17,
    nodeChecks_of_five (s := nodeShift 60) rfl oballGroupP60N18G0 oballGroupP60N18G1
      oballGroupP60N18G2 oballGroupP60N18G3 oballGroupP60N18G4 oballOutputP60N18,
    nodeChecks_of_five (s := nodeShift 60) rfl oballGroupP60N19G0 oballGroupP60N19G1
      oballGroupP60N19G2 oballGroupP60N19G3 oballGroupP60N19G4 oballOutputP60N19,
    nodeChecks_of_five (s := nodeShift 60) rfl oballGroupP60N20G0 oballGroupP60N20G1
      oballGroupP60N20G2 oballGroupP60N20G3 oballGroupP60N20G4 oballOutputP60N20,
    nodeChecks_of_five (s := nodeShift 60) rfl oballGroupP60N21G0 oballGroupP60N21G1
      oballGroupP60N21G2 oballGroupP60N21G3 oballGroupP60N21G4 oballOutputP60N21,
    nodeChecks_of_five (s := nodeShift 60) rfl oballGroupP60N22G0 oballGroupP60N22G1
      oballGroupP60N22G2 oballGroupP60N22G3 oballGroupP60N22G4 oballOutputP60N22,
    nodeChecks_of_five (s := nodeShift 60) rfl oballGroupP60N23G0 oballGroupP60N23G1
      oballGroupP60N23G2 oballGroupP60N23G3 oballGroupP60N23G4 oballOutputP60N23,
    nodeChecks_of_five (s := nodeShift 60) rfl oballGroupP60N24G0 oballGroupP60N24G1
      oballGroupP60N24G2 oballGroupP60N24G3 oballGroupP60N24G4 oballOutputP60N24,
    nodeChecks_of_five (s := nodeShift 60) rfl oballGroupP60N25G0 oballGroupP60N25G1
      oballGroupP60N25G2 oballGroupP60N25G3 oballGroupP60N25G4 oballOutputP60N25,
    nodeChecks_of_five (s := nodeShift 60) rfl oballGroupP60N26G0 oballGroupP60N26G1
      oballGroupP60N26G2 oballGroupP60N26G3 oballGroupP60N26G4 oballOutputP60N26,
    nodeChecks_of_five (s := nodeShift 60) rfl oballGroupP60N27G0 oballGroupP60N27G1
      oballGroupP60N27G2 oballGroupP60N27G3 oballGroupP60N27G4 oballOutputP60N27,
    nodeChecks_of_five (s := nodeShift 60) rfl oballGroupP60N28G0 oballGroupP60N28G1
      oballGroupP60N28G2 oballGroupP60N28G3 oballGroupP60N28G4 oballOutputP60N28,
    nodeChecks_of_five (s := nodeShift 60) rfl oballGroupP60N29G0 oballGroupP60N29G1
      oballGroupP60N29G2 oballGroupP60N29G3 oballGroupP60N29G4 oballOutputP60N29,
    nodeChecks_of_five (s := nodeShift 60) rfl oballGroupP60N30G0 oballGroupP60N30G1
      oballGroupP60N30G2 oballGroupP60N30G3 oballGroupP60N30G4 oballOutputP60N30,
    nodeChecks_of_five (s := nodeShift 60) rfl oballGroupP60N31G0 oballGroupP60N31G1
      oballGroupP60N31G2 oballGroupP60N31G3 oballGroupP60N31G4 oballOutputP60N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `60`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP60G0 : ℕ := kernel_nat% (panelSumNat 60 0 oballPanelOutP60)

/-- The literal of the block `0` of panel `60` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP60G0 :
    (oballPanelSumP60G0 : ℤ) = panelSumInt 60 0 oballPanelOutP60 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `60`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP60G1 : ℕ := kernel_nat% (panelSumNat 60 1 oballPanelOutP60)

/-- The literal of the block `1` of panel `60` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP60G1 :
    (oballPanelSumP60G1 : ℤ) = panelSumInt 60 1 oballPanelOutP60 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `60`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP60G2 : ℕ := kernel_nat% (panelSumNat 60 2 oballPanelOutP60)

/-- The literal of the block `2` of panel `60` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP60G2 :
    (oballPanelSumP60G2 : ℤ) = panelSumInt 60 2 oballPanelOutP60 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `60`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP60G3 : ℕ := kernel_nat% (panelSumNat 60 3 oballPanelOutP60)

/-- The literal of the block `3` of panel `60` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP60G3 :
    (oballPanelSumP60G3 : ℤ) = panelSumInt 60 3 oballPanelOutP60 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `60`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP60G4 : ℕ := kernel_nat% (panelSumNat 60 4 oballPanelOutP60)

/-- The literal of the block `4` of panel `60` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP60G4 :
    (oballPanelSumP60G4 : ℤ) = panelSumInt 60 4 oballPanelOutP60 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `60`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP60 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP60G0, oballPanelSumP60G1, oballPanelSumP60G2, oballPanelSumP60G3,
    oballPanelSumP60G4] g 0

/-- **The sums of the rule on panel `60`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 60` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP60 : ∀ g < 5, (oballPanelSumsP60 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 60 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 60 g fun i hi ↦ (oballPanelChecksP60 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP60G0, oballPanelSumEqP60G1, oballPanelSumEqP60G2,
    oballPanelSumEqP60G3, oballPanelSumEqP60G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
