/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P11Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P11Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P11Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P11Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P11Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P11Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P11Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P11Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `11`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `11` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP11` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP11` (one example): `NodeChecks 11 i (oballPanelOutP11 i)` for `i < 32`.
* `oballPanelSumP11G<g>`, `oballPanelSumEqP11G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP11`, `oballPanelPairSumP11` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 11` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 11` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP11N<i>G<g>`,
`oballOutputP11N<i>` of the node modules `P11Q0.lean` to `P11Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `11`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP11 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP11N0, oballOutP11N1, oballOutP11N2, oballOutP11N3, oballOutP11N4,
    oballOutP11N5, oballOutP11N6, oballOutP11N7, oballOutP11N8, oballOutP11N9,
    oballOutP11N10, oballOutP11N11, oballOutP11N12, oballOutP11N13, oballOutP11N14,
    oballOutP11N15, oballOutP11N16, oballOutP11N17, oballOutP11N18, oballOutP11N19,
    oballOutP11N20, oballOutP11N21, oballOutP11N22, oballOutP11N23, oballOutP11N24,
    oballOutP11N25, oballOutP11N26, oballOutP11N27, oballOutP11N28, oballOutP11N29,
    oballOutP11N30, oballOutP11N31] i 0

/-- **Every node of panel `11` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP11 : ∀ i < 32, NodeChecks 11 i (oballPanelOutP11 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 11) rfl oballGroupP11N0G0 oballGroupP11N0G1 oballGroupP11N0G2
      oballGroupP11N0G3 oballGroupP11N0G4 oballOutputP11N0,
    nodeChecks_of_five (s := nodeShift 11) rfl oballGroupP11N1G0 oballGroupP11N1G1 oballGroupP11N1G2
      oballGroupP11N1G3 oballGroupP11N1G4 oballOutputP11N1,
    nodeChecks_of_five (s := nodeShift 11) rfl oballGroupP11N2G0 oballGroupP11N2G1 oballGroupP11N2G2
      oballGroupP11N2G3 oballGroupP11N2G4 oballOutputP11N2,
    nodeChecks_of_five (s := nodeShift 11) rfl oballGroupP11N3G0 oballGroupP11N3G1 oballGroupP11N3G2
      oballGroupP11N3G3 oballGroupP11N3G4 oballOutputP11N3,
    nodeChecks_of_five (s := nodeShift 11) rfl oballGroupP11N4G0 oballGroupP11N4G1 oballGroupP11N4G2
      oballGroupP11N4G3 oballGroupP11N4G4 oballOutputP11N4,
    nodeChecks_of_five (s := nodeShift 11) rfl oballGroupP11N5G0 oballGroupP11N5G1 oballGroupP11N5G2
      oballGroupP11N5G3 oballGroupP11N5G4 oballOutputP11N5,
    nodeChecks_of_five (s := nodeShift 11) rfl oballGroupP11N6G0 oballGroupP11N6G1 oballGroupP11N6G2
      oballGroupP11N6G3 oballGroupP11N6G4 oballOutputP11N6,
    nodeChecks_of_five (s := nodeShift 11) rfl oballGroupP11N7G0 oballGroupP11N7G1 oballGroupP11N7G2
      oballGroupP11N7G3 oballGroupP11N7G4 oballOutputP11N7,
    nodeChecks_of_five (s := nodeShift 11) rfl oballGroupP11N8G0 oballGroupP11N8G1 oballGroupP11N8G2
      oballGroupP11N8G3 oballGroupP11N8G4 oballOutputP11N8,
    nodeChecks_of_five (s := nodeShift 11) rfl oballGroupP11N9G0 oballGroupP11N9G1 oballGroupP11N9G2
      oballGroupP11N9G3 oballGroupP11N9G4 oballOutputP11N9,
    nodeChecks_of_five (s := nodeShift 11) rfl oballGroupP11N10G0 oballGroupP11N10G1
      oballGroupP11N10G2 oballGroupP11N10G3 oballGroupP11N10G4 oballOutputP11N10,
    nodeChecks_of_five (s := nodeShift 11) rfl oballGroupP11N11G0 oballGroupP11N11G1
      oballGroupP11N11G2 oballGroupP11N11G3 oballGroupP11N11G4 oballOutputP11N11,
    nodeChecks_of_five (s := nodeShift 11) rfl oballGroupP11N12G0 oballGroupP11N12G1
      oballGroupP11N12G2 oballGroupP11N12G3 oballGroupP11N12G4 oballOutputP11N12,
    nodeChecks_of_five (s := nodeShift 11) rfl oballGroupP11N13G0 oballGroupP11N13G1
      oballGroupP11N13G2 oballGroupP11N13G3 oballGroupP11N13G4 oballOutputP11N13,
    nodeChecks_of_five (s := nodeShift 11) rfl oballGroupP11N14G0 oballGroupP11N14G1
      oballGroupP11N14G2 oballGroupP11N14G3 oballGroupP11N14G4 oballOutputP11N14,
    nodeChecks_of_five (s := nodeShift 11) rfl oballGroupP11N15G0 oballGroupP11N15G1
      oballGroupP11N15G2 oballGroupP11N15G3 oballGroupP11N15G4 oballOutputP11N15,
    nodeChecks_of_five (s := nodeShift 11) rfl oballGroupP11N16G0 oballGroupP11N16G1
      oballGroupP11N16G2 oballGroupP11N16G3 oballGroupP11N16G4 oballOutputP11N16,
    nodeChecks_of_five (s := nodeShift 11) rfl oballGroupP11N17G0 oballGroupP11N17G1
      oballGroupP11N17G2 oballGroupP11N17G3 oballGroupP11N17G4 oballOutputP11N17,
    nodeChecks_of_five (s := nodeShift 11) rfl oballGroupP11N18G0 oballGroupP11N18G1
      oballGroupP11N18G2 oballGroupP11N18G3 oballGroupP11N18G4 oballOutputP11N18,
    nodeChecks_of_five (s := nodeShift 11) rfl oballGroupP11N19G0 oballGroupP11N19G1
      oballGroupP11N19G2 oballGroupP11N19G3 oballGroupP11N19G4 oballOutputP11N19,
    nodeChecks_of_five (s := nodeShift 11) rfl oballGroupP11N20G0 oballGroupP11N20G1
      oballGroupP11N20G2 oballGroupP11N20G3 oballGroupP11N20G4 oballOutputP11N20,
    nodeChecks_of_five (s := nodeShift 11) rfl oballGroupP11N21G0 oballGroupP11N21G1
      oballGroupP11N21G2 oballGroupP11N21G3 oballGroupP11N21G4 oballOutputP11N21,
    nodeChecks_of_five (s := nodeShift 11) rfl oballGroupP11N22G0 oballGroupP11N22G1
      oballGroupP11N22G2 oballGroupP11N22G3 oballGroupP11N22G4 oballOutputP11N22,
    nodeChecks_of_five (s := nodeShift 11) rfl oballGroupP11N23G0 oballGroupP11N23G1
      oballGroupP11N23G2 oballGroupP11N23G3 oballGroupP11N23G4 oballOutputP11N23,
    nodeChecks_of_five (s := nodeShift 11) rfl oballGroupP11N24G0 oballGroupP11N24G1
      oballGroupP11N24G2 oballGroupP11N24G3 oballGroupP11N24G4 oballOutputP11N24,
    nodeChecks_of_five (s := nodeShift 11) rfl oballGroupP11N25G0 oballGroupP11N25G1
      oballGroupP11N25G2 oballGroupP11N25G3 oballGroupP11N25G4 oballOutputP11N25,
    nodeChecks_of_five (s := nodeShift 11) rfl oballGroupP11N26G0 oballGroupP11N26G1
      oballGroupP11N26G2 oballGroupP11N26G3 oballGroupP11N26G4 oballOutputP11N26,
    nodeChecks_of_five (s := nodeShift 11) rfl oballGroupP11N27G0 oballGroupP11N27G1
      oballGroupP11N27G2 oballGroupP11N27G3 oballGroupP11N27G4 oballOutputP11N27,
    nodeChecks_of_five (s := nodeShift 11) rfl oballGroupP11N28G0 oballGroupP11N28G1
      oballGroupP11N28G2 oballGroupP11N28G3 oballGroupP11N28G4 oballOutputP11N28,
    nodeChecks_of_five (s := nodeShift 11) rfl oballGroupP11N29G0 oballGroupP11N29G1
      oballGroupP11N29G2 oballGroupP11N29G3 oballGroupP11N29G4 oballOutputP11N29,
    nodeChecks_of_five (s := nodeShift 11) rfl oballGroupP11N30G0 oballGroupP11N30G1
      oballGroupP11N30G2 oballGroupP11N30G3 oballGroupP11N30G4 oballOutputP11N30,
    nodeChecks_of_five (s := nodeShift 11) rfl oballGroupP11N31G0 oballGroupP11N31G1
      oballGroupP11N31G2 oballGroupP11N31G3 oballGroupP11N31G4 oballOutputP11N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `11`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP11G0 : ℕ := kernel_nat% (panelSumNat 11 0 oballPanelOutP11)

/-- The literal of the block `0` of panel `11` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP11G0 :
    (oballPanelSumP11G0 : ℤ) = panelSumInt 11 0 oballPanelOutP11 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `11`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP11G1 : ℕ := kernel_nat% (panelSumNat 11 1 oballPanelOutP11)

/-- The literal of the block `1` of panel `11` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP11G1 :
    (oballPanelSumP11G1 : ℤ) = panelSumInt 11 1 oballPanelOutP11 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `11`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP11G2 : ℕ := kernel_nat% (panelSumNat 11 2 oballPanelOutP11)

/-- The literal of the block `2` of panel `11` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP11G2 :
    (oballPanelSumP11G2 : ℤ) = panelSumInt 11 2 oballPanelOutP11 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `11`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP11G3 : ℕ := kernel_nat% (panelSumNat 11 3 oballPanelOutP11)

/-- The literal of the block `3` of panel `11` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP11G3 :
    (oballPanelSumP11G3 : ℤ) = panelSumInt 11 3 oballPanelOutP11 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `11`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP11G4 : ℕ := kernel_nat% (panelSumNat 11 4 oballPanelOutP11)

/-- The literal of the block `4` of panel `11` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP11G4 :
    (oballPanelSumP11G4 : ℤ) = panelSumInt 11 4 oballPanelOutP11 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `11`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP11 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP11G0, oballPanelSumP11G1, oballPanelSumP11G2, oballPanelSumP11G3,
    oballPanelSumP11G4] g 0

/-- **The sums of the rule on panel `11`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 11` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP11 : ∀ g < 5, (oballPanelSumsP11 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 11 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 11 g fun i hi ↦ (oballPanelChecksP11 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP11G0, oballPanelSumEqP11G1, oballPanelSumEqP11G2,
    oballPanelSumEqP11G3, oballPanelSumEqP11G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
