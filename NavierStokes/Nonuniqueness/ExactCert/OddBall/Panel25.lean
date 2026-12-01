/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P25Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P25Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P25Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P25Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P25Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P25Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P25Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P25Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `25`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `25` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP25` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP25` (one example): `NodeChecks 25 i (oballPanelOutP25 i)` for `i < 32`.
* `oballPanelSumP25G<g>`, `oballPanelSumEqP25G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP25`, `oballPanelPairSumP25` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 25` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 25` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP25N<i>G<g>`,
`oballOutputP25N<i>` of the node modules `P25Q0.lean` to `P25Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `25`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP25 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP25N0, oballOutP25N1, oballOutP25N2, oballOutP25N3, oballOutP25N4,
    oballOutP25N5, oballOutP25N6, oballOutP25N7, oballOutP25N8, oballOutP25N9,
    oballOutP25N10, oballOutP25N11, oballOutP25N12, oballOutP25N13, oballOutP25N14,
    oballOutP25N15, oballOutP25N16, oballOutP25N17, oballOutP25N18, oballOutP25N19,
    oballOutP25N20, oballOutP25N21, oballOutP25N22, oballOutP25N23, oballOutP25N24,
    oballOutP25N25, oballOutP25N26, oballOutP25N27, oballOutP25N28, oballOutP25N29,
    oballOutP25N30, oballOutP25N31] i 0

/-- **Every node of panel `25` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP25 : ∀ i < 32, NodeChecks 25 i (oballPanelOutP25 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 25) rfl oballGroupP25N0G0 oballGroupP25N0G1 oballGroupP25N0G2
      oballGroupP25N0G3 oballGroupP25N0G4 oballOutputP25N0,
    nodeChecks_of_five (s := nodeShift 25) rfl oballGroupP25N1G0 oballGroupP25N1G1 oballGroupP25N1G2
      oballGroupP25N1G3 oballGroupP25N1G4 oballOutputP25N1,
    nodeChecks_of_five (s := nodeShift 25) rfl oballGroupP25N2G0 oballGroupP25N2G1 oballGroupP25N2G2
      oballGroupP25N2G3 oballGroupP25N2G4 oballOutputP25N2,
    nodeChecks_of_five (s := nodeShift 25) rfl oballGroupP25N3G0 oballGroupP25N3G1 oballGroupP25N3G2
      oballGroupP25N3G3 oballGroupP25N3G4 oballOutputP25N3,
    nodeChecks_of_five (s := nodeShift 25) rfl oballGroupP25N4G0 oballGroupP25N4G1 oballGroupP25N4G2
      oballGroupP25N4G3 oballGroupP25N4G4 oballOutputP25N4,
    nodeChecks_of_five (s := nodeShift 25) rfl oballGroupP25N5G0 oballGroupP25N5G1 oballGroupP25N5G2
      oballGroupP25N5G3 oballGroupP25N5G4 oballOutputP25N5,
    nodeChecks_of_five (s := nodeShift 25) rfl oballGroupP25N6G0 oballGroupP25N6G1 oballGroupP25N6G2
      oballGroupP25N6G3 oballGroupP25N6G4 oballOutputP25N6,
    nodeChecks_of_five (s := nodeShift 25) rfl oballGroupP25N7G0 oballGroupP25N7G1 oballGroupP25N7G2
      oballGroupP25N7G3 oballGroupP25N7G4 oballOutputP25N7,
    nodeChecks_of_five (s := nodeShift 25) rfl oballGroupP25N8G0 oballGroupP25N8G1 oballGroupP25N8G2
      oballGroupP25N8G3 oballGroupP25N8G4 oballOutputP25N8,
    nodeChecks_of_five (s := nodeShift 25) rfl oballGroupP25N9G0 oballGroupP25N9G1 oballGroupP25N9G2
      oballGroupP25N9G3 oballGroupP25N9G4 oballOutputP25N9,
    nodeChecks_of_five (s := nodeShift 25) rfl oballGroupP25N10G0 oballGroupP25N10G1
      oballGroupP25N10G2 oballGroupP25N10G3 oballGroupP25N10G4 oballOutputP25N10,
    nodeChecks_of_five (s := nodeShift 25) rfl oballGroupP25N11G0 oballGroupP25N11G1
      oballGroupP25N11G2 oballGroupP25N11G3 oballGroupP25N11G4 oballOutputP25N11,
    nodeChecks_of_five (s := nodeShift 25) rfl oballGroupP25N12G0 oballGroupP25N12G1
      oballGroupP25N12G2 oballGroupP25N12G3 oballGroupP25N12G4 oballOutputP25N12,
    nodeChecks_of_five (s := nodeShift 25) rfl oballGroupP25N13G0 oballGroupP25N13G1
      oballGroupP25N13G2 oballGroupP25N13G3 oballGroupP25N13G4 oballOutputP25N13,
    nodeChecks_of_five (s := nodeShift 25) rfl oballGroupP25N14G0 oballGroupP25N14G1
      oballGroupP25N14G2 oballGroupP25N14G3 oballGroupP25N14G4 oballOutputP25N14,
    nodeChecks_of_five (s := nodeShift 25) rfl oballGroupP25N15G0 oballGroupP25N15G1
      oballGroupP25N15G2 oballGroupP25N15G3 oballGroupP25N15G4 oballOutputP25N15,
    nodeChecks_of_five (s := nodeShift 25) rfl oballGroupP25N16G0 oballGroupP25N16G1
      oballGroupP25N16G2 oballGroupP25N16G3 oballGroupP25N16G4 oballOutputP25N16,
    nodeChecks_of_five (s := nodeShift 25) rfl oballGroupP25N17G0 oballGroupP25N17G1
      oballGroupP25N17G2 oballGroupP25N17G3 oballGroupP25N17G4 oballOutputP25N17,
    nodeChecks_of_five (s := nodeShift 25) rfl oballGroupP25N18G0 oballGroupP25N18G1
      oballGroupP25N18G2 oballGroupP25N18G3 oballGroupP25N18G4 oballOutputP25N18,
    nodeChecks_of_five (s := nodeShift 25) rfl oballGroupP25N19G0 oballGroupP25N19G1
      oballGroupP25N19G2 oballGroupP25N19G3 oballGroupP25N19G4 oballOutputP25N19,
    nodeChecks_of_five (s := nodeShift 25) rfl oballGroupP25N20G0 oballGroupP25N20G1
      oballGroupP25N20G2 oballGroupP25N20G3 oballGroupP25N20G4 oballOutputP25N20,
    nodeChecks_of_five (s := nodeShift 25) rfl oballGroupP25N21G0 oballGroupP25N21G1
      oballGroupP25N21G2 oballGroupP25N21G3 oballGroupP25N21G4 oballOutputP25N21,
    nodeChecks_of_five (s := nodeShift 25) rfl oballGroupP25N22G0 oballGroupP25N22G1
      oballGroupP25N22G2 oballGroupP25N22G3 oballGroupP25N22G4 oballOutputP25N22,
    nodeChecks_of_five (s := nodeShift 25) rfl oballGroupP25N23G0 oballGroupP25N23G1
      oballGroupP25N23G2 oballGroupP25N23G3 oballGroupP25N23G4 oballOutputP25N23,
    nodeChecks_of_five (s := nodeShift 25) rfl oballGroupP25N24G0 oballGroupP25N24G1
      oballGroupP25N24G2 oballGroupP25N24G3 oballGroupP25N24G4 oballOutputP25N24,
    nodeChecks_of_five (s := nodeShift 25) rfl oballGroupP25N25G0 oballGroupP25N25G1
      oballGroupP25N25G2 oballGroupP25N25G3 oballGroupP25N25G4 oballOutputP25N25,
    nodeChecks_of_five (s := nodeShift 25) rfl oballGroupP25N26G0 oballGroupP25N26G1
      oballGroupP25N26G2 oballGroupP25N26G3 oballGroupP25N26G4 oballOutputP25N26,
    nodeChecks_of_five (s := nodeShift 25) rfl oballGroupP25N27G0 oballGroupP25N27G1
      oballGroupP25N27G2 oballGroupP25N27G3 oballGroupP25N27G4 oballOutputP25N27,
    nodeChecks_of_five (s := nodeShift 25) rfl oballGroupP25N28G0 oballGroupP25N28G1
      oballGroupP25N28G2 oballGroupP25N28G3 oballGroupP25N28G4 oballOutputP25N28,
    nodeChecks_of_five (s := nodeShift 25) rfl oballGroupP25N29G0 oballGroupP25N29G1
      oballGroupP25N29G2 oballGroupP25N29G3 oballGroupP25N29G4 oballOutputP25N29,
    nodeChecks_of_five (s := nodeShift 25) rfl oballGroupP25N30G0 oballGroupP25N30G1
      oballGroupP25N30G2 oballGroupP25N30G3 oballGroupP25N30G4 oballOutputP25N30,
    nodeChecks_of_five (s := nodeShift 25) rfl oballGroupP25N31G0 oballGroupP25N31G1
      oballGroupP25N31G2 oballGroupP25N31G3 oballGroupP25N31G4 oballOutputP25N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `25`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP25G0 : ℕ := kernel_nat% (panelSumNat 25 0 oballPanelOutP25)

/-- The literal of the block `0` of panel `25` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP25G0 :
    (oballPanelSumP25G0 : ℤ) = panelSumInt 25 0 oballPanelOutP25 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `25`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP25G1 : ℕ := kernel_nat% (panelSumNat 25 1 oballPanelOutP25)

/-- The literal of the block `1` of panel `25` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP25G1 :
    (oballPanelSumP25G1 : ℤ) = panelSumInt 25 1 oballPanelOutP25 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `25`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP25G2 : ℕ := kernel_nat% (panelSumNat 25 2 oballPanelOutP25)

/-- The literal of the block `2` of panel `25` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP25G2 :
    (oballPanelSumP25G2 : ℤ) = panelSumInt 25 2 oballPanelOutP25 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `25`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP25G3 : ℕ := kernel_nat% (panelSumNat 25 3 oballPanelOutP25)

/-- The literal of the block `3` of panel `25` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP25G3 :
    (oballPanelSumP25G3 : ℤ) = panelSumInt 25 3 oballPanelOutP25 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `25`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP25G4 : ℕ := kernel_nat% (panelSumNat 25 4 oballPanelOutP25)

/-- The literal of the block `4` of panel `25` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP25G4 :
    (oballPanelSumP25G4 : ℤ) = panelSumInt 25 4 oballPanelOutP25 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `25`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP25 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP25G0, oballPanelSumP25G1, oballPanelSumP25G2, oballPanelSumP25G3,
    oballPanelSumP25G4] g 0

/-- **The sums of the rule on panel `25`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 25` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP25 : ∀ g < 5, (oballPanelSumsP25 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 25 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 25 g fun i hi ↦ (oballPanelChecksP25 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP25G0, oballPanelSumEqP25G1, oballPanelSumEqP25G2,
    oballPanelSumEqP25G3, oballPanelSumEqP25G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
