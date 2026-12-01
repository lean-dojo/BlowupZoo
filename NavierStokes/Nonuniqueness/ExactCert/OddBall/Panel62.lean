/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P62Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P62Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P62Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P62Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P62Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P62Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P62Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P62Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `62`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `62` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP62` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP62` (one example): `NodeChecks 62 i (oballPanelOutP62 i)` for `i < 32`.
* `oballPanelSumP62G<g>`, `oballPanelSumEqP62G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP62`, `oballPanelPairSumP62` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 62` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 62` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP62N<i>G<g>`,
`oballOutputP62N<i>` of the node modules `P62Q0.lean` to `P62Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `62`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP62 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP62N0, oballOutP62N1, oballOutP62N2, oballOutP62N3, oballOutP62N4,
    oballOutP62N5, oballOutP62N6, oballOutP62N7, oballOutP62N8, oballOutP62N9,
    oballOutP62N10, oballOutP62N11, oballOutP62N12, oballOutP62N13, oballOutP62N14,
    oballOutP62N15, oballOutP62N16, oballOutP62N17, oballOutP62N18, oballOutP62N19,
    oballOutP62N20, oballOutP62N21, oballOutP62N22, oballOutP62N23, oballOutP62N24,
    oballOutP62N25, oballOutP62N26, oballOutP62N27, oballOutP62N28, oballOutP62N29,
    oballOutP62N30, oballOutP62N31] i 0

/-- **Every node of panel `62` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP62 : ∀ i < 32, NodeChecks 62 i (oballPanelOutP62 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 62) rfl oballGroupP62N0G0 oballGroupP62N0G1 oballGroupP62N0G2
      oballGroupP62N0G3 oballGroupP62N0G4 oballOutputP62N0,
    nodeChecks_of_five (s := nodeShift 62) rfl oballGroupP62N1G0 oballGroupP62N1G1 oballGroupP62N1G2
      oballGroupP62N1G3 oballGroupP62N1G4 oballOutputP62N1,
    nodeChecks_of_five (s := nodeShift 62) rfl oballGroupP62N2G0 oballGroupP62N2G1 oballGroupP62N2G2
      oballGroupP62N2G3 oballGroupP62N2G4 oballOutputP62N2,
    nodeChecks_of_five (s := nodeShift 62) rfl oballGroupP62N3G0 oballGroupP62N3G1 oballGroupP62N3G2
      oballGroupP62N3G3 oballGroupP62N3G4 oballOutputP62N3,
    nodeChecks_of_five (s := nodeShift 62) rfl oballGroupP62N4G0 oballGroupP62N4G1 oballGroupP62N4G2
      oballGroupP62N4G3 oballGroupP62N4G4 oballOutputP62N4,
    nodeChecks_of_five (s := nodeShift 62) rfl oballGroupP62N5G0 oballGroupP62N5G1 oballGroupP62N5G2
      oballGroupP62N5G3 oballGroupP62N5G4 oballOutputP62N5,
    nodeChecks_of_five (s := nodeShift 62) rfl oballGroupP62N6G0 oballGroupP62N6G1 oballGroupP62N6G2
      oballGroupP62N6G3 oballGroupP62N6G4 oballOutputP62N6,
    nodeChecks_of_five (s := nodeShift 62) rfl oballGroupP62N7G0 oballGroupP62N7G1 oballGroupP62N7G2
      oballGroupP62N7G3 oballGroupP62N7G4 oballOutputP62N7,
    nodeChecks_of_five (s := nodeShift 62) rfl oballGroupP62N8G0 oballGroupP62N8G1 oballGroupP62N8G2
      oballGroupP62N8G3 oballGroupP62N8G4 oballOutputP62N8,
    nodeChecks_of_five (s := nodeShift 62) rfl oballGroupP62N9G0 oballGroupP62N9G1 oballGroupP62N9G2
      oballGroupP62N9G3 oballGroupP62N9G4 oballOutputP62N9,
    nodeChecks_of_five (s := nodeShift 62) rfl oballGroupP62N10G0 oballGroupP62N10G1
      oballGroupP62N10G2 oballGroupP62N10G3 oballGroupP62N10G4 oballOutputP62N10,
    nodeChecks_of_five (s := nodeShift 62) rfl oballGroupP62N11G0 oballGroupP62N11G1
      oballGroupP62N11G2 oballGroupP62N11G3 oballGroupP62N11G4 oballOutputP62N11,
    nodeChecks_of_five (s := nodeShift 62) rfl oballGroupP62N12G0 oballGroupP62N12G1
      oballGroupP62N12G2 oballGroupP62N12G3 oballGroupP62N12G4 oballOutputP62N12,
    nodeChecks_of_five (s := nodeShift 62) rfl oballGroupP62N13G0 oballGroupP62N13G1
      oballGroupP62N13G2 oballGroupP62N13G3 oballGroupP62N13G4 oballOutputP62N13,
    nodeChecks_of_five (s := nodeShift 62) rfl oballGroupP62N14G0 oballGroupP62N14G1
      oballGroupP62N14G2 oballGroupP62N14G3 oballGroupP62N14G4 oballOutputP62N14,
    nodeChecks_of_five (s := nodeShift 62) rfl oballGroupP62N15G0 oballGroupP62N15G1
      oballGroupP62N15G2 oballGroupP62N15G3 oballGroupP62N15G4 oballOutputP62N15,
    nodeChecks_of_five (s := nodeShift 62) rfl oballGroupP62N16G0 oballGroupP62N16G1
      oballGroupP62N16G2 oballGroupP62N16G3 oballGroupP62N16G4 oballOutputP62N16,
    nodeChecks_of_five (s := nodeShift 62) rfl oballGroupP62N17G0 oballGroupP62N17G1
      oballGroupP62N17G2 oballGroupP62N17G3 oballGroupP62N17G4 oballOutputP62N17,
    nodeChecks_of_five (s := nodeShift 62) rfl oballGroupP62N18G0 oballGroupP62N18G1
      oballGroupP62N18G2 oballGroupP62N18G3 oballGroupP62N18G4 oballOutputP62N18,
    nodeChecks_of_five (s := nodeShift 62) rfl oballGroupP62N19G0 oballGroupP62N19G1
      oballGroupP62N19G2 oballGroupP62N19G3 oballGroupP62N19G4 oballOutputP62N19,
    nodeChecks_of_five (s := nodeShift 62) rfl oballGroupP62N20G0 oballGroupP62N20G1
      oballGroupP62N20G2 oballGroupP62N20G3 oballGroupP62N20G4 oballOutputP62N20,
    nodeChecks_of_five (s := nodeShift 62) rfl oballGroupP62N21G0 oballGroupP62N21G1
      oballGroupP62N21G2 oballGroupP62N21G3 oballGroupP62N21G4 oballOutputP62N21,
    nodeChecks_of_five (s := nodeShift 62) rfl oballGroupP62N22G0 oballGroupP62N22G1
      oballGroupP62N22G2 oballGroupP62N22G3 oballGroupP62N22G4 oballOutputP62N22,
    nodeChecks_of_five (s := nodeShift 62) rfl oballGroupP62N23G0 oballGroupP62N23G1
      oballGroupP62N23G2 oballGroupP62N23G3 oballGroupP62N23G4 oballOutputP62N23,
    nodeChecks_of_five (s := nodeShift 62) rfl oballGroupP62N24G0 oballGroupP62N24G1
      oballGroupP62N24G2 oballGroupP62N24G3 oballGroupP62N24G4 oballOutputP62N24,
    nodeChecks_of_five (s := nodeShift 62) rfl oballGroupP62N25G0 oballGroupP62N25G1
      oballGroupP62N25G2 oballGroupP62N25G3 oballGroupP62N25G4 oballOutputP62N25,
    nodeChecks_of_five (s := nodeShift 62) rfl oballGroupP62N26G0 oballGroupP62N26G1
      oballGroupP62N26G2 oballGroupP62N26G3 oballGroupP62N26G4 oballOutputP62N26,
    nodeChecks_of_five (s := nodeShift 62) rfl oballGroupP62N27G0 oballGroupP62N27G1
      oballGroupP62N27G2 oballGroupP62N27G3 oballGroupP62N27G4 oballOutputP62N27,
    nodeChecks_of_five (s := nodeShift 62) rfl oballGroupP62N28G0 oballGroupP62N28G1
      oballGroupP62N28G2 oballGroupP62N28G3 oballGroupP62N28G4 oballOutputP62N28,
    nodeChecks_of_five (s := nodeShift 62) rfl oballGroupP62N29G0 oballGroupP62N29G1
      oballGroupP62N29G2 oballGroupP62N29G3 oballGroupP62N29G4 oballOutputP62N29,
    nodeChecks_of_five (s := nodeShift 62) rfl oballGroupP62N30G0 oballGroupP62N30G1
      oballGroupP62N30G2 oballGroupP62N30G3 oballGroupP62N30G4 oballOutputP62N30,
    nodeChecks_of_five (s := nodeShift 62) rfl oballGroupP62N31G0 oballGroupP62N31G1
      oballGroupP62N31G2 oballGroupP62N31G3 oballGroupP62N31G4 oballOutputP62N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `62`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP62G0 : ℕ := kernel_nat% (panelSumNat 62 0 oballPanelOutP62)

/-- The literal of the block `0` of panel `62` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP62G0 :
    (oballPanelSumP62G0 : ℤ) = panelSumInt 62 0 oballPanelOutP62 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `62`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP62G1 : ℕ := kernel_nat% (panelSumNat 62 1 oballPanelOutP62)

/-- The literal of the block `1` of panel `62` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP62G1 :
    (oballPanelSumP62G1 : ℤ) = panelSumInt 62 1 oballPanelOutP62 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `62`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP62G2 : ℕ := kernel_nat% (panelSumNat 62 2 oballPanelOutP62)

/-- The literal of the block `2` of panel `62` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP62G2 :
    (oballPanelSumP62G2 : ℤ) = panelSumInt 62 2 oballPanelOutP62 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `62`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP62G3 : ℕ := kernel_nat% (panelSumNat 62 3 oballPanelOutP62)

/-- The literal of the block `3` of panel `62` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP62G3 :
    (oballPanelSumP62G3 : ℤ) = panelSumInt 62 3 oballPanelOutP62 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `62`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP62G4 : ℕ := kernel_nat% (panelSumNat 62 4 oballPanelOutP62)

/-- The literal of the block `4` of panel `62` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP62G4 :
    (oballPanelSumP62G4 : ℤ) = panelSumInt 62 4 oballPanelOutP62 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `62`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP62 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP62G0, oballPanelSumP62G1, oballPanelSumP62G2, oballPanelSumP62G3,
    oballPanelSumP62G4] g 0

/-- **The sums of the rule on panel `62`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 62` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP62 : ∀ g < 5, (oballPanelSumsP62 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 62 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 62 g fun i hi ↦ (oballPanelChecksP62 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP62G0, oballPanelSumEqP62G1, oballPanelSumEqP62G2,
    oballPanelSumEqP62G3, oballPanelSumEqP62G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
