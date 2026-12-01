/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P19Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P19Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P19Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P19Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P19Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P19Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P19Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P19Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `19`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `19` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP19` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP19` (one example): `NodeChecks 19 i (oballPanelOutP19 i)` for `i < 32`.
* `oballPanelSumP19G<g>`, `oballPanelSumEqP19G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP19`, `oballPanelPairSumP19` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 19` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 19` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP19N<i>G<g>`,
`oballOutputP19N<i>` of the node modules `P19Q0.lean` to `P19Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `19`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP19 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP19N0, oballOutP19N1, oballOutP19N2, oballOutP19N3, oballOutP19N4,
    oballOutP19N5, oballOutP19N6, oballOutP19N7, oballOutP19N8, oballOutP19N9,
    oballOutP19N10, oballOutP19N11, oballOutP19N12, oballOutP19N13, oballOutP19N14,
    oballOutP19N15, oballOutP19N16, oballOutP19N17, oballOutP19N18, oballOutP19N19,
    oballOutP19N20, oballOutP19N21, oballOutP19N22, oballOutP19N23, oballOutP19N24,
    oballOutP19N25, oballOutP19N26, oballOutP19N27, oballOutP19N28, oballOutP19N29,
    oballOutP19N30, oballOutP19N31] i 0

/-- **Every node of panel `19` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP19 : ∀ i < 32, NodeChecks 19 i (oballPanelOutP19 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 19) rfl oballGroupP19N0G0 oballGroupP19N0G1 oballGroupP19N0G2
      oballGroupP19N0G3 oballGroupP19N0G4 oballOutputP19N0,
    nodeChecks_of_five (s := nodeShift 19) rfl oballGroupP19N1G0 oballGroupP19N1G1 oballGroupP19N1G2
      oballGroupP19N1G3 oballGroupP19N1G4 oballOutputP19N1,
    nodeChecks_of_five (s := nodeShift 19) rfl oballGroupP19N2G0 oballGroupP19N2G1 oballGroupP19N2G2
      oballGroupP19N2G3 oballGroupP19N2G4 oballOutputP19N2,
    nodeChecks_of_five (s := nodeShift 19) rfl oballGroupP19N3G0 oballGroupP19N3G1 oballGroupP19N3G2
      oballGroupP19N3G3 oballGroupP19N3G4 oballOutputP19N3,
    nodeChecks_of_five (s := nodeShift 19) rfl oballGroupP19N4G0 oballGroupP19N4G1 oballGroupP19N4G2
      oballGroupP19N4G3 oballGroupP19N4G4 oballOutputP19N4,
    nodeChecks_of_five (s := nodeShift 19) rfl oballGroupP19N5G0 oballGroupP19N5G1 oballGroupP19N5G2
      oballGroupP19N5G3 oballGroupP19N5G4 oballOutputP19N5,
    nodeChecks_of_five (s := nodeShift 19) rfl oballGroupP19N6G0 oballGroupP19N6G1 oballGroupP19N6G2
      oballGroupP19N6G3 oballGroupP19N6G4 oballOutputP19N6,
    nodeChecks_of_five (s := nodeShift 19) rfl oballGroupP19N7G0 oballGroupP19N7G1 oballGroupP19N7G2
      oballGroupP19N7G3 oballGroupP19N7G4 oballOutputP19N7,
    nodeChecks_of_five (s := nodeShift 19) rfl oballGroupP19N8G0 oballGroupP19N8G1 oballGroupP19N8G2
      oballGroupP19N8G3 oballGroupP19N8G4 oballOutputP19N8,
    nodeChecks_of_five (s := nodeShift 19) rfl oballGroupP19N9G0 oballGroupP19N9G1 oballGroupP19N9G2
      oballGroupP19N9G3 oballGroupP19N9G4 oballOutputP19N9,
    nodeChecks_of_five (s := nodeShift 19) rfl oballGroupP19N10G0 oballGroupP19N10G1
      oballGroupP19N10G2 oballGroupP19N10G3 oballGroupP19N10G4 oballOutputP19N10,
    nodeChecks_of_five (s := nodeShift 19) rfl oballGroupP19N11G0 oballGroupP19N11G1
      oballGroupP19N11G2 oballGroupP19N11G3 oballGroupP19N11G4 oballOutputP19N11,
    nodeChecks_of_five (s := nodeShift 19) rfl oballGroupP19N12G0 oballGroupP19N12G1
      oballGroupP19N12G2 oballGroupP19N12G3 oballGroupP19N12G4 oballOutputP19N12,
    nodeChecks_of_five (s := nodeShift 19) rfl oballGroupP19N13G0 oballGroupP19N13G1
      oballGroupP19N13G2 oballGroupP19N13G3 oballGroupP19N13G4 oballOutputP19N13,
    nodeChecks_of_five (s := nodeShift 19) rfl oballGroupP19N14G0 oballGroupP19N14G1
      oballGroupP19N14G2 oballGroupP19N14G3 oballGroupP19N14G4 oballOutputP19N14,
    nodeChecks_of_five (s := nodeShift 19) rfl oballGroupP19N15G0 oballGroupP19N15G1
      oballGroupP19N15G2 oballGroupP19N15G3 oballGroupP19N15G4 oballOutputP19N15,
    nodeChecks_of_five (s := nodeShift 19) rfl oballGroupP19N16G0 oballGroupP19N16G1
      oballGroupP19N16G2 oballGroupP19N16G3 oballGroupP19N16G4 oballOutputP19N16,
    nodeChecks_of_five (s := nodeShift 19) rfl oballGroupP19N17G0 oballGroupP19N17G1
      oballGroupP19N17G2 oballGroupP19N17G3 oballGroupP19N17G4 oballOutputP19N17,
    nodeChecks_of_five (s := nodeShift 19) rfl oballGroupP19N18G0 oballGroupP19N18G1
      oballGroupP19N18G2 oballGroupP19N18G3 oballGroupP19N18G4 oballOutputP19N18,
    nodeChecks_of_five (s := nodeShift 19) rfl oballGroupP19N19G0 oballGroupP19N19G1
      oballGroupP19N19G2 oballGroupP19N19G3 oballGroupP19N19G4 oballOutputP19N19,
    nodeChecks_of_five (s := nodeShift 19) rfl oballGroupP19N20G0 oballGroupP19N20G1
      oballGroupP19N20G2 oballGroupP19N20G3 oballGroupP19N20G4 oballOutputP19N20,
    nodeChecks_of_five (s := nodeShift 19) rfl oballGroupP19N21G0 oballGroupP19N21G1
      oballGroupP19N21G2 oballGroupP19N21G3 oballGroupP19N21G4 oballOutputP19N21,
    nodeChecks_of_five (s := nodeShift 19) rfl oballGroupP19N22G0 oballGroupP19N22G1
      oballGroupP19N22G2 oballGroupP19N22G3 oballGroupP19N22G4 oballOutputP19N22,
    nodeChecks_of_five (s := nodeShift 19) rfl oballGroupP19N23G0 oballGroupP19N23G1
      oballGroupP19N23G2 oballGroupP19N23G3 oballGroupP19N23G4 oballOutputP19N23,
    nodeChecks_of_five (s := nodeShift 19) rfl oballGroupP19N24G0 oballGroupP19N24G1
      oballGroupP19N24G2 oballGroupP19N24G3 oballGroupP19N24G4 oballOutputP19N24,
    nodeChecks_of_five (s := nodeShift 19) rfl oballGroupP19N25G0 oballGroupP19N25G1
      oballGroupP19N25G2 oballGroupP19N25G3 oballGroupP19N25G4 oballOutputP19N25,
    nodeChecks_of_five (s := nodeShift 19) rfl oballGroupP19N26G0 oballGroupP19N26G1
      oballGroupP19N26G2 oballGroupP19N26G3 oballGroupP19N26G4 oballOutputP19N26,
    nodeChecks_of_five (s := nodeShift 19) rfl oballGroupP19N27G0 oballGroupP19N27G1
      oballGroupP19N27G2 oballGroupP19N27G3 oballGroupP19N27G4 oballOutputP19N27,
    nodeChecks_of_five (s := nodeShift 19) rfl oballGroupP19N28G0 oballGroupP19N28G1
      oballGroupP19N28G2 oballGroupP19N28G3 oballGroupP19N28G4 oballOutputP19N28,
    nodeChecks_of_five (s := nodeShift 19) rfl oballGroupP19N29G0 oballGroupP19N29G1
      oballGroupP19N29G2 oballGroupP19N29G3 oballGroupP19N29G4 oballOutputP19N29,
    nodeChecks_of_five (s := nodeShift 19) rfl oballGroupP19N30G0 oballGroupP19N30G1
      oballGroupP19N30G2 oballGroupP19N30G3 oballGroupP19N30G4 oballOutputP19N30,
    nodeChecks_of_five (s := nodeShift 19) rfl oballGroupP19N31G0 oballGroupP19N31G1
      oballGroupP19N31G2 oballGroupP19N31G3 oballGroupP19N31G4 oballOutputP19N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `19`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP19G0 : ℕ := kernel_nat% (panelSumNat 19 0 oballPanelOutP19)

/-- The literal of the block `0` of panel `19` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP19G0 :
    (oballPanelSumP19G0 : ℤ) = panelSumInt 19 0 oballPanelOutP19 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `19`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP19G1 : ℕ := kernel_nat% (panelSumNat 19 1 oballPanelOutP19)

/-- The literal of the block `1` of panel `19` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP19G1 :
    (oballPanelSumP19G1 : ℤ) = panelSumInt 19 1 oballPanelOutP19 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `19`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP19G2 : ℕ := kernel_nat% (panelSumNat 19 2 oballPanelOutP19)

/-- The literal of the block `2` of panel `19` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP19G2 :
    (oballPanelSumP19G2 : ℤ) = panelSumInt 19 2 oballPanelOutP19 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `19`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP19G3 : ℕ := kernel_nat% (panelSumNat 19 3 oballPanelOutP19)

/-- The literal of the block `3` of panel `19` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP19G3 :
    (oballPanelSumP19G3 : ℤ) = panelSumInt 19 3 oballPanelOutP19 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `19`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP19G4 : ℕ := kernel_nat% (panelSumNat 19 4 oballPanelOutP19)

/-- The literal of the block `4` of panel `19` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP19G4 :
    (oballPanelSumP19G4 : ℤ) = panelSumInt 19 4 oballPanelOutP19 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `19`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP19 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP19G0, oballPanelSumP19G1, oballPanelSumP19G2, oballPanelSumP19G3,
    oballPanelSumP19G4] g 0

/-- **The sums of the rule on panel `19`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 19` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP19 : ∀ g < 5, (oballPanelSumsP19 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 19 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 19 g fun i hi ↦ (oballPanelChecksP19 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP19G0, oballPanelSumEqP19G1, oballPanelSumEqP19G2,
    oballPanelSumEqP19G3, oballPanelSumEqP19G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
