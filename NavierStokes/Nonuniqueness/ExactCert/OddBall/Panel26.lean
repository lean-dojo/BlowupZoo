/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P26Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P26Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P26Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P26Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P26Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P26Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P26Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P26Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `26`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `26` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP26` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP26` (one example): `NodeChecks 26 i (oballPanelOutP26 i)` for `i < 32`.
* `oballPanelSumP26G<g>`, `oballPanelSumEqP26G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP26`, `oballPanelPairSumP26` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 26` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 26` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP26N<i>G<g>`,
`oballOutputP26N<i>` of the node modules `P26Q0.lean` to `P26Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `26`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP26 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP26N0, oballOutP26N1, oballOutP26N2, oballOutP26N3, oballOutP26N4,
    oballOutP26N5, oballOutP26N6, oballOutP26N7, oballOutP26N8, oballOutP26N9,
    oballOutP26N10, oballOutP26N11, oballOutP26N12, oballOutP26N13, oballOutP26N14,
    oballOutP26N15, oballOutP26N16, oballOutP26N17, oballOutP26N18, oballOutP26N19,
    oballOutP26N20, oballOutP26N21, oballOutP26N22, oballOutP26N23, oballOutP26N24,
    oballOutP26N25, oballOutP26N26, oballOutP26N27, oballOutP26N28, oballOutP26N29,
    oballOutP26N30, oballOutP26N31] i 0

/-- **Every node of panel `26` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP26 : ∀ i < 32, NodeChecks 26 i (oballPanelOutP26 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 26) rfl oballGroupP26N0G0 oballGroupP26N0G1 oballGroupP26N0G2
      oballGroupP26N0G3 oballGroupP26N0G4 oballOutputP26N0,
    nodeChecks_of_five (s := nodeShift 26) rfl oballGroupP26N1G0 oballGroupP26N1G1 oballGroupP26N1G2
      oballGroupP26N1G3 oballGroupP26N1G4 oballOutputP26N1,
    nodeChecks_of_five (s := nodeShift 26) rfl oballGroupP26N2G0 oballGroupP26N2G1 oballGroupP26N2G2
      oballGroupP26N2G3 oballGroupP26N2G4 oballOutputP26N2,
    nodeChecks_of_five (s := nodeShift 26) rfl oballGroupP26N3G0 oballGroupP26N3G1 oballGroupP26N3G2
      oballGroupP26N3G3 oballGroupP26N3G4 oballOutputP26N3,
    nodeChecks_of_five (s := nodeShift 26) rfl oballGroupP26N4G0 oballGroupP26N4G1 oballGroupP26N4G2
      oballGroupP26N4G3 oballGroupP26N4G4 oballOutputP26N4,
    nodeChecks_of_five (s := nodeShift 26) rfl oballGroupP26N5G0 oballGroupP26N5G1 oballGroupP26N5G2
      oballGroupP26N5G3 oballGroupP26N5G4 oballOutputP26N5,
    nodeChecks_of_five (s := nodeShift 26) rfl oballGroupP26N6G0 oballGroupP26N6G1 oballGroupP26N6G2
      oballGroupP26N6G3 oballGroupP26N6G4 oballOutputP26N6,
    nodeChecks_of_five (s := nodeShift 26) rfl oballGroupP26N7G0 oballGroupP26N7G1 oballGroupP26N7G2
      oballGroupP26N7G3 oballGroupP26N7G4 oballOutputP26N7,
    nodeChecks_of_five (s := nodeShift 26) rfl oballGroupP26N8G0 oballGroupP26N8G1 oballGroupP26N8G2
      oballGroupP26N8G3 oballGroupP26N8G4 oballOutputP26N8,
    nodeChecks_of_five (s := nodeShift 26) rfl oballGroupP26N9G0 oballGroupP26N9G1 oballGroupP26N9G2
      oballGroupP26N9G3 oballGroupP26N9G4 oballOutputP26N9,
    nodeChecks_of_five (s := nodeShift 26) rfl oballGroupP26N10G0 oballGroupP26N10G1
      oballGroupP26N10G2 oballGroupP26N10G3 oballGroupP26N10G4 oballOutputP26N10,
    nodeChecks_of_five (s := nodeShift 26) rfl oballGroupP26N11G0 oballGroupP26N11G1
      oballGroupP26N11G2 oballGroupP26N11G3 oballGroupP26N11G4 oballOutputP26N11,
    nodeChecks_of_five (s := nodeShift 26) rfl oballGroupP26N12G0 oballGroupP26N12G1
      oballGroupP26N12G2 oballGroupP26N12G3 oballGroupP26N12G4 oballOutputP26N12,
    nodeChecks_of_five (s := nodeShift 26) rfl oballGroupP26N13G0 oballGroupP26N13G1
      oballGroupP26N13G2 oballGroupP26N13G3 oballGroupP26N13G4 oballOutputP26N13,
    nodeChecks_of_five (s := nodeShift 26) rfl oballGroupP26N14G0 oballGroupP26N14G1
      oballGroupP26N14G2 oballGroupP26N14G3 oballGroupP26N14G4 oballOutputP26N14,
    nodeChecks_of_five (s := nodeShift 26) rfl oballGroupP26N15G0 oballGroupP26N15G1
      oballGroupP26N15G2 oballGroupP26N15G3 oballGroupP26N15G4 oballOutputP26N15,
    nodeChecks_of_five (s := nodeShift 26) rfl oballGroupP26N16G0 oballGroupP26N16G1
      oballGroupP26N16G2 oballGroupP26N16G3 oballGroupP26N16G4 oballOutputP26N16,
    nodeChecks_of_five (s := nodeShift 26) rfl oballGroupP26N17G0 oballGroupP26N17G1
      oballGroupP26N17G2 oballGroupP26N17G3 oballGroupP26N17G4 oballOutputP26N17,
    nodeChecks_of_five (s := nodeShift 26) rfl oballGroupP26N18G0 oballGroupP26N18G1
      oballGroupP26N18G2 oballGroupP26N18G3 oballGroupP26N18G4 oballOutputP26N18,
    nodeChecks_of_five (s := nodeShift 26) rfl oballGroupP26N19G0 oballGroupP26N19G1
      oballGroupP26N19G2 oballGroupP26N19G3 oballGroupP26N19G4 oballOutputP26N19,
    nodeChecks_of_five (s := nodeShift 26) rfl oballGroupP26N20G0 oballGroupP26N20G1
      oballGroupP26N20G2 oballGroupP26N20G3 oballGroupP26N20G4 oballOutputP26N20,
    nodeChecks_of_five (s := nodeShift 26) rfl oballGroupP26N21G0 oballGroupP26N21G1
      oballGroupP26N21G2 oballGroupP26N21G3 oballGroupP26N21G4 oballOutputP26N21,
    nodeChecks_of_five (s := nodeShift 26) rfl oballGroupP26N22G0 oballGroupP26N22G1
      oballGroupP26N22G2 oballGroupP26N22G3 oballGroupP26N22G4 oballOutputP26N22,
    nodeChecks_of_five (s := nodeShift 26) rfl oballGroupP26N23G0 oballGroupP26N23G1
      oballGroupP26N23G2 oballGroupP26N23G3 oballGroupP26N23G4 oballOutputP26N23,
    nodeChecks_of_five (s := nodeShift 26) rfl oballGroupP26N24G0 oballGroupP26N24G1
      oballGroupP26N24G2 oballGroupP26N24G3 oballGroupP26N24G4 oballOutputP26N24,
    nodeChecks_of_five (s := nodeShift 26) rfl oballGroupP26N25G0 oballGroupP26N25G1
      oballGroupP26N25G2 oballGroupP26N25G3 oballGroupP26N25G4 oballOutputP26N25,
    nodeChecks_of_five (s := nodeShift 26) rfl oballGroupP26N26G0 oballGroupP26N26G1
      oballGroupP26N26G2 oballGroupP26N26G3 oballGroupP26N26G4 oballOutputP26N26,
    nodeChecks_of_five (s := nodeShift 26) rfl oballGroupP26N27G0 oballGroupP26N27G1
      oballGroupP26N27G2 oballGroupP26N27G3 oballGroupP26N27G4 oballOutputP26N27,
    nodeChecks_of_five (s := nodeShift 26) rfl oballGroupP26N28G0 oballGroupP26N28G1
      oballGroupP26N28G2 oballGroupP26N28G3 oballGroupP26N28G4 oballOutputP26N28,
    nodeChecks_of_five (s := nodeShift 26) rfl oballGroupP26N29G0 oballGroupP26N29G1
      oballGroupP26N29G2 oballGroupP26N29G3 oballGroupP26N29G4 oballOutputP26N29,
    nodeChecks_of_five (s := nodeShift 26) rfl oballGroupP26N30G0 oballGroupP26N30G1
      oballGroupP26N30G2 oballGroupP26N30G3 oballGroupP26N30G4 oballOutputP26N30,
    nodeChecks_of_five (s := nodeShift 26) rfl oballGroupP26N31G0 oballGroupP26N31G1
      oballGroupP26N31G2 oballGroupP26N31G3 oballGroupP26N31G4 oballOutputP26N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `26`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP26G0 : ℕ := kernel_nat% (panelSumNat 26 0 oballPanelOutP26)

/-- The literal of the block `0` of panel `26` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP26G0 :
    (oballPanelSumP26G0 : ℤ) = panelSumInt 26 0 oballPanelOutP26 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `26`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP26G1 : ℕ := kernel_nat% (panelSumNat 26 1 oballPanelOutP26)

/-- The literal of the block `1` of panel `26` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP26G1 :
    (oballPanelSumP26G1 : ℤ) = panelSumInt 26 1 oballPanelOutP26 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `26`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP26G2 : ℕ := kernel_nat% (panelSumNat 26 2 oballPanelOutP26)

/-- The literal of the block `2` of panel `26` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP26G2 :
    (oballPanelSumP26G2 : ℤ) = panelSumInt 26 2 oballPanelOutP26 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `26`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP26G3 : ℕ := kernel_nat% (panelSumNat 26 3 oballPanelOutP26)

/-- The literal of the block `3` of panel `26` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP26G3 :
    (oballPanelSumP26G3 : ℤ) = panelSumInt 26 3 oballPanelOutP26 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `26`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP26G4 : ℕ := kernel_nat% (panelSumNat 26 4 oballPanelOutP26)

/-- The literal of the block `4` of panel `26` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP26G4 :
    (oballPanelSumP26G4 : ℤ) = panelSumInt 26 4 oballPanelOutP26 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `26`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP26 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP26G0, oballPanelSumP26G1, oballPanelSumP26G2, oballPanelSumP26G3,
    oballPanelSumP26G4] g 0

/-- **The sums of the rule on panel `26`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 26` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP26 : ∀ g < 5, (oballPanelSumsP26 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 26 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 26 g fun i hi ↦ (oballPanelChecksP26 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP26G0, oballPanelSumEqP26G1, oballPanelSumEqP26G2,
    oballPanelSumEqP26G3, oballPanelSumEqP26G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
