/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P4Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P4Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P4Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P4Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P4Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P4Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P4Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P4Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `4`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `4` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP4` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP4` (one example): `NodeChecks 4 i (oballPanelOutP4 i)` for `i < 32`.
* `oballPanelSumP4G<g>`, `oballPanelSumEqP4G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP4`, `oballPanelPairSumP4` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 4` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 4` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP4N<i>G<g>`,
`oballOutputP4N<i>` of the node modules `P4Q0.lean` to `P4Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `4`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP4 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP4N0, oballOutP4N1, oballOutP4N2, oballOutP4N3, oballOutP4N4, oballOutP4N5,
    oballOutP4N6, oballOutP4N7, oballOutP4N8, oballOutP4N9, oballOutP4N10, oballOutP4N11,
    oballOutP4N12, oballOutP4N13, oballOutP4N14, oballOutP4N15, oballOutP4N16,
    oballOutP4N17, oballOutP4N18, oballOutP4N19, oballOutP4N20, oballOutP4N21,
    oballOutP4N22, oballOutP4N23, oballOutP4N24, oballOutP4N25, oballOutP4N26,
    oballOutP4N27, oballOutP4N28, oballOutP4N29, oballOutP4N30, oballOutP4N31] i 0

/-- **Every node of panel `4` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP4 : ∀ i < 32, NodeChecks 4 i (oballPanelOutP4 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 4) rfl oballGroupP4N0G0 oballGroupP4N0G1 oballGroupP4N0G2
      oballGroupP4N0G3 oballGroupP4N0G4 oballOutputP4N0,
    nodeChecks_of_five (s := nodeShift 4) rfl oballGroupP4N1G0 oballGroupP4N1G1 oballGroupP4N1G2
      oballGroupP4N1G3 oballGroupP4N1G4 oballOutputP4N1,
    nodeChecks_of_five (s := nodeShift 4) rfl oballGroupP4N2G0 oballGroupP4N2G1 oballGroupP4N2G2
      oballGroupP4N2G3 oballGroupP4N2G4 oballOutputP4N2,
    nodeChecks_of_five (s := nodeShift 4) rfl oballGroupP4N3G0 oballGroupP4N3G1 oballGroupP4N3G2
      oballGroupP4N3G3 oballGroupP4N3G4 oballOutputP4N3,
    nodeChecks_of_five (s := nodeShift 4) rfl oballGroupP4N4G0 oballGroupP4N4G1 oballGroupP4N4G2
      oballGroupP4N4G3 oballGroupP4N4G4 oballOutputP4N4,
    nodeChecks_of_five (s := nodeShift 4) rfl oballGroupP4N5G0 oballGroupP4N5G1 oballGroupP4N5G2
      oballGroupP4N5G3 oballGroupP4N5G4 oballOutputP4N5,
    nodeChecks_of_five (s := nodeShift 4) rfl oballGroupP4N6G0 oballGroupP4N6G1 oballGroupP4N6G2
      oballGroupP4N6G3 oballGroupP4N6G4 oballOutputP4N6,
    nodeChecks_of_five (s := nodeShift 4) rfl oballGroupP4N7G0 oballGroupP4N7G1 oballGroupP4N7G2
      oballGroupP4N7G3 oballGroupP4N7G4 oballOutputP4N7,
    nodeChecks_of_five (s := nodeShift 4) rfl oballGroupP4N8G0 oballGroupP4N8G1 oballGroupP4N8G2
      oballGroupP4N8G3 oballGroupP4N8G4 oballOutputP4N8,
    nodeChecks_of_five (s := nodeShift 4) rfl oballGroupP4N9G0 oballGroupP4N9G1 oballGroupP4N9G2
      oballGroupP4N9G3 oballGroupP4N9G4 oballOutputP4N9,
    nodeChecks_of_five (s := nodeShift 4) rfl oballGroupP4N10G0 oballGroupP4N10G1 oballGroupP4N10G2
      oballGroupP4N10G3 oballGroupP4N10G4 oballOutputP4N10,
    nodeChecks_of_five (s := nodeShift 4) rfl oballGroupP4N11G0 oballGroupP4N11G1 oballGroupP4N11G2
      oballGroupP4N11G3 oballGroupP4N11G4 oballOutputP4N11,
    nodeChecks_of_five (s := nodeShift 4) rfl oballGroupP4N12G0 oballGroupP4N12G1 oballGroupP4N12G2
      oballGroupP4N12G3 oballGroupP4N12G4 oballOutputP4N12,
    nodeChecks_of_five (s := nodeShift 4) rfl oballGroupP4N13G0 oballGroupP4N13G1 oballGroupP4N13G2
      oballGroupP4N13G3 oballGroupP4N13G4 oballOutputP4N13,
    nodeChecks_of_five (s := nodeShift 4) rfl oballGroupP4N14G0 oballGroupP4N14G1 oballGroupP4N14G2
      oballGroupP4N14G3 oballGroupP4N14G4 oballOutputP4N14,
    nodeChecks_of_five (s := nodeShift 4) rfl oballGroupP4N15G0 oballGroupP4N15G1 oballGroupP4N15G2
      oballGroupP4N15G3 oballGroupP4N15G4 oballOutputP4N15,
    nodeChecks_of_five (s := nodeShift 4) rfl oballGroupP4N16G0 oballGroupP4N16G1 oballGroupP4N16G2
      oballGroupP4N16G3 oballGroupP4N16G4 oballOutputP4N16,
    nodeChecks_of_five (s := nodeShift 4) rfl oballGroupP4N17G0 oballGroupP4N17G1 oballGroupP4N17G2
      oballGroupP4N17G3 oballGroupP4N17G4 oballOutputP4N17,
    nodeChecks_of_five (s := nodeShift 4) rfl oballGroupP4N18G0 oballGroupP4N18G1 oballGroupP4N18G2
      oballGroupP4N18G3 oballGroupP4N18G4 oballOutputP4N18,
    nodeChecks_of_five (s := nodeShift 4) rfl oballGroupP4N19G0 oballGroupP4N19G1 oballGroupP4N19G2
      oballGroupP4N19G3 oballGroupP4N19G4 oballOutputP4N19,
    nodeChecks_of_five (s := nodeShift 4) rfl oballGroupP4N20G0 oballGroupP4N20G1 oballGroupP4N20G2
      oballGroupP4N20G3 oballGroupP4N20G4 oballOutputP4N20,
    nodeChecks_of_five (s := nodeShift 4) rfl oballGroupP4N21G0 oballGroupP4N21G1 oballGroupP4N21G2
      oballGroupP4N21G3 oballGroupP4N21G4 oballOutputP4N21,
    nodeChecks_of_five (s := nodeShift 4) rfl oballGroupP4N22G0 oballGroupP4N22G1 oballGroupP4N22G2
      oballGroupP4N22G3 oballGroupP4N22G4 oballOutputP4N22,
    nodeChecks_of_five (s := nodeShift 4) rfl oballGroupP4N23G0 oballGroupP4N23G1 oballGroupP4N23G2
      oballGroupP4N23G3 oballGroupP4N23G4 oballOutputP4N23,
    nodeChecks_of_five (s := nodeShift 4) rfl oballGroupP4N24G0 oballGroupP4N24G1 oballGroupP4N24G2
      oballGroupP4N24G3 oballGroupP4N24G4 oballOutputP4N24,
    nodeChecks_of_five (s := nodeShift 4) rfl oballGroupP4N25G0 oballGroupP4N25G1 oballGroupP4N25G2
      oballGroupP4N25G3 oballGroupP4N25G4 oballOutputP4N25,
    nodeChecks_of_five (s := nodeShift 4) rfl oballGroupP4N26G0 oballGroupP4N26G1 oballGroupP4N26G2
      oballGroupP4N26G3 oballGroupP4N26G4 oballOutputP4N26,
    nodeChecks_of_five (s := nodeShift 4) rfl oballGroupP4N27G0 oballGroupP4N27G1 oballGroupP4N27G2
      oballGroupP4N27G3 oballGroupP4N27G4 oballOutputP4N27,
    nodeChecks_of_five (s := nodeShift 4) rfl oballGroupP4N28G0 oballGroupP4N28G1 oballGroupP4N28G2
      oballGroupP4N28G3 oballGroupP4N28G4 oballOutputP4N28,
    nodeChecks_of_five (s := nodeShift 4) rfl oballGroupP4N29G0 oballGroupP4N29G1 oballGroupP4N29G2
      oballGroupP4N29G3 oballGroupP4N29G4 oballOutputP4N29,
    nodeChecks_of_five (s := nodeShift 4) rfl oballGroupP4N30G0 oballGroupP4N30G1 oballGroupP4N30G2
      oballGroupP4N30G3 oballGroupP4N30G4 oballOutputP4N30,
    nodeChecks_of_five (s := nodeShift 4) rfl oballGroupP4N31G0 oballGroupP4N31G1 oballGroupP4N31G2
      oballGroupP4N31G3 oballGroupP4N31G4 oballOutputP4N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `4`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP4G0 : ℕ := kernel_nat% (panelSumNat 4 0 oballPanelOutP4)

/-- The literal of the block `0` of panel `4` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP4G0 :
    (oballPanelSumP4G0 : ℤ) = panelSumInt 4 0 oballPanelOutP4 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `4`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP4G1 : ℕ := kernel_nat% (panelSumNat 4 1 oballPanelOutP4)

/-- The literal of the block `1` of panel `4` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP4G1 :
    (oballPanelSumP4G1 : ℤ) = panelSumInt 4 1 oballPanelOutP4 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `4`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP4G2 : ℕ := kernel_nat% (panelSumNat 4 2 oballPanelOutP4)

/-- The literal of the block `2` of panel `4` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP4G2 :
    (oballPanelSumP4G2 : ℤ) = panelSumInt 4 2 oballPanelOutP4 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `4`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP4G3 : ℕ := kernel_nat% (panelSumNat 4 3 oballPanelOutP4)

/-- The literal of the block `3` of panel `4` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP4G3 :
    (oballPanelSumP4G3 : ℤ) = panelSumInt 4 3 oballPanelOutP4 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `4`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP4G4 : ℕ := kernel_nat% (panelSumNat 4 4 oballPanelOutP4)

/-- The literal of the block `4` of panel `4` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP4G4 :
    (oballPanelSumP4G4 : ℤ) = panelSumInt 4 4 oballPanelOutP4 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `4`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP4 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP4G0, oballPanelSumP4G1, oballPanelSumP4G2, oballPanelSumP4G3,
    oballPanelSumP4G4] g 0

/-- **The sums of the rule on panel `4`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 4` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP4 : ∀ g < 5, (oballPanelSumsP4 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 4 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 4 g fun i hi ↦ (oballPanelChecksP4 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP4G0, oballPanelSumEqP4G1, oballPanelSumEqP4G2, oballPanelSumEqP4G3,
    oballPanelSumEqP4G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
