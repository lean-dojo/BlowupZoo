/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P40Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P40Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P40Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P40Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P40Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P40Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P40Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P40Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `40`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `40` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP40` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP40` (one example): `NodeChecks 40 i (oballPanelOutP40 i)` for `i < 32`.
* `oballPanelSumP40G<g>`, `oballPanelSumEqP40G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP40`, `oballPanelPairSumP40` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 40` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 40` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP40N<i>G<g>`,
`oballOutputP40N<i>` of the node modules `P40Q0.lean` to `P40Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `40`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP40 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP40N0, oballOutP40N1, oballOutP40N2, oballOutP40N3, oballOutP40N4,
    oballOutP40N5, oballOutP40N6, oballOutP40N7, oballOutP40N8, oballOutP40N9,
    oballOutP40N10, oballOutP40N11, oballOutP40N12, oballOutP40N13, oballOutP40N14,
    oballOutP40N15, oballOutP40N16, oballOutP40N17, oballOutP40N18, oballOutP40N19,
    oballOutP40N20, oballOutP40N21, oballOutP40N22, oballOutP40N23, oballOutP40N24,
    oballOutP40N25, oballOutP40N26, oballOutP40N27, oballOutP40N28, oballOutP40N29,
    oballOutP40N30, oballOutP40N31] i 0

/-- **Every node of panel `40` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP40 : ∀ i < 32, NodeChecks 40 i (oballPanelOutP40 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 40) rfl oballGroupP40N0G0 oballGroupP40N0G1 oballGroupP40N0G2
      oballGroupP40N0G3 oballGroupP40N0G4 oballOutputP40N0,
    nodeChecks_of_five (s := nodeShift 40) rfl oballGroupP40N1G0 oballGroupP40N1G1 oballGroupP40N1G2
      oballGroupP40N1G3 oballGroupP40N1G4 oballOutputP40N1,
    nodeChecks_of_five (s := nodeShift 40) rfl oballGroupP40N2G0 oballGroupP40N2G1 oballGroupP40N2G2
      oballGroupP40N2G3 oballGroupP40N2G4 oballOutputP40N2,
    nodeChecks_of_five (s := nodeShift 40) rfl oballGroupP40N3G0 oballGroupP40N3G1 oballGroupP40N3G2
      oballGroupP40N3G3 oballGroupP40N3G4 oballOutputP40N3,
    nodeChecks_of_five (s := nodeShift 40) rfl oballGroupP40N4G0 oballGroupP40N4G1 oballGroupP40N4G2
      oballGroupP40N4G3 oballGroupP40N4G4 oballOutputP40N4,
    nodeChecks_of_five (s := nodeShift 40) rfl oballGroupP40N5G0 oballGroupP40N5G1 oballGroupP40N5G2
      oballGroupP40N5G3 oballGroupP40N5G4 oballOutputP40N5,
    nodeChecks_of_five (s := nodeShift 40) rfl oballGroupP40N6G0 oballGroupP40N6G1 oballGroupP40N6G2
      oballGroupP40N6G3 oballGroupP40N6G4 oballOutputP40N6,
    nodeChecks_of_five (s := nodeShift 40) rfl oballGroupP40N7G0 oballGroupP40N7G1 oballGroupP40N7G2
      oballGroupP40N7G3 oballGroupP40N7G4 oballOutputP40N7,
    nodeChecks_of_five (s := nodeShift 40) rfl oballGroupP40N8G0 oballGroupP40N8G1 oballGroupP40N8G2
      oballGroupP40N8G3 oballGroupP40N8G4 oballOutputP40N8,
    nodeChecks_of_five (s := nodeShift 40) rfl oballGroupP40N9G0 oballGroupP40N9G1 oballGroupP40N9G2
      oballGroupP40N9G3 oballGroupP40N9G4 oballOutputP40N9,
    nodeChecks_of_five (s := nodeShift 40) rfl oballGroupP40N10G0 oballGroupP40N10G1
      oballGroupP40N10G2 oballGroupP40N10G3 oballGroupP40N10G4 oballOutputP40N10,
    nodeChecks_of_five (s := nodeShift 40) rfl oballGroupP40N11G0 oballGroupP40N11G1
      oballGroupP40N11G2 oballGroupP40N11G3 oballGroupP40N11G4 oballOutputP40N11,
    nodeChecks_of_five (s := nodeShift 40) rfl oballGroupP40N12G0 oballGroupP40N12G1
      oballGroupP40N12G2 oballGroupP40N12G3 oballGroupP40N12G4 oballOutputP40N12,
    nodeChecks_of_five (s := nodeShift 40) rfl oballGroupP40N13G0 oballGroupP40N13G1
      oballGroupP40N13G2 oballGroupP40N13G3 oballGroupP40N13G4 oballOutputP40N13,
    nodeChecks_of_five (s := nodeShift 40) rfl oballGroupP40N14G0 oballGroupP40N14G1
      oballGroupP40N14G2 oballGroupP40N14G3 oballGroupP40N14G4 oballOutputP40N14,
    nodeChecks_of_five (s := nodeShift 40) rfl oballGroupP40N15G0 oballGroupP40N15G1
      oballGroupP40N15G2 oballGroupP40N15G3 oballGroupP40N15G4 oballOutputP40N15,
    nodeChecks_of_five (s := nodeShift 40) rfl oballGroupP40N16G0 oballGroupP40N16G1
      oballGroupP40N16G2 oballGroupP40N16G3 oballGroupP40N16G4 oballOutputP40N16,
    nodeChecks_of_five (s := nodeShift 40) rfl oballGroupP40N17G0 oballGroupP40N17G1
      oballGroupP40N17G2 oballGroupP40N17G3 oballGroupP40N17G4 oballOutputP40N17,
    nodeChecks_of_five (s := nodeShift 40) rfl oballGroupP40N18G0 oballGroupP40N18G1
      oballGroupP40N18G2 oballGroupP40N18G3 oballGroupP40N18G4 oballOutputP40N18,
    nodeChecks_of_five (s := nodeShift 40) rfl oballGroupP40N19G0 oballGroupP40N19G1
      oballGroupP40N19G2 oballGroupP40N19G3 oballGroupP40N19G4 oballOutputP40N19,
    nodeChecks_of_five (s := nodeShift 40) rfl oballGroupP40N20G0 oballGroupP40N20G1
      oballGroupP40N20G2 oballGroupP40N20G3 oballGroupP40N20G4 oballOutputP40N20,
    nodeChecks_of_five (s := nodeShift 40) rfl oballGroupP40N21G0 oballGroupP40N21G1
      oballGroupP40N21G2 oballGroupP40N21G3 oballGroupP40N21G4 oballOutputP40N21,
    nodeChecks_of_five (s := nodeShift 40) rfl oballGroupP40N22G0 oballGroupP40N22G1
      oballGroupP40N22G2 oballGroupP40N22G3 oballGroupP40N22G4 oballOutputP40N22,
    nodeChecks_of_five (s := nodeShift 40) rfl oballGroupP40N23G0 oballGroupP40N23G1
      oballGroupP40N23G2 oballGroupP40N23G3 oballGroupP40N23G4 oballOutputP40N23,
    nodeChecks_of_five (s := nodeShift 40) rfl oballGroupP40N24G0 oballGroupP40N24G1
      oballGroupP40N24G2 oballGroupP40N24G3 oballGroupP40N24G4 oballOutputP40N24,
    nodeChecks_of_five (s := nodeShift 40) rfl oballGroupP40N25G0 oballGroupP40N25G1
      oballGroupP40N25G2 oballGroupP40N25G3 oballGroupP40N25G4 oballOutputP40N25,
    nodeChecks_of_five (s := nodeShift 40) rfl oballGroupP40N26G0 oballGroupP40N26G1
      oballGroupP40N26G2 oballGroupP40N26G3 oballGroupP40N26G4 oballOutputP40N26,
    nodeChecks_of_five (s := nodeShift 40) rfl oballGroupP40N27G0 oballGroupP40N27G1
      oballGroupP40N27G2 oballGroupP40N27G3 oballGroupP40N27G4 oballOutputP40N27,
    nodeChecks_of_five (s := nodeShift 40) rfl oballGroupP40N28G0 oballGroupP40N28G1
      oballGroupP40N28G2 oballGroupP40N28G3 oballGroupP40N28G4 oballOutputP40N28,
    nodeChecks_of_five (s := nodeShift 40) rfl oballGroupP40N29G0 oballGroupP40N29G1
      oballGroupP40N29G2 oballGroupP40N29G3 oballGroupP40N29G4 oballOutputP40N29,
    nodeChecks_of_five (s := nodeShift 40) rfl oballGroupP40N30G0 oballGroupP40N30G1
      oballGroupP40N30G2 oballGroupP40N30G3 oballGroupP40N30G4 oballOutputP40N30,
    nodeChecks_of_five (s := nodeShift 40) rfl oballGroupP40N31G0 oballGroupP40N31G1
      oballGroupP40N31G2 oballGroupP40N31G3 oballGroupP40N31G4 oballOutputP40N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `40`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP40G0 : ℕ := kernel_nat% (panelSumNat 40 0 oballPanelOutP40)

/-- The literal of the block `0` of panel `40` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP40G0 :
    (oballPanelSumP40G0 : ℤ) = panelSumInt 40 0 oballPanelOutP40 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `40`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP40G1 : ℕ := kernel_nat% (panelSumNat 40 1 oballPanelOutP40)

/-- The literal of the block `1` of panel `40` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP40G1 :
    (oballPanelSumP40G1 : ℤ) = panelSumInt 40 1 oballPanelOutP40 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `40`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP40G2 : ℕ := kernel_nat% (panelSumNat 40 2 oballPanelOutP40)

/-- The literal of the block `2` of panel `40` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP40G2 :
    (oballPanelSumP40G2 : ℤ) = panelSumInt 40 2 oballPanelOutP40 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `40`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP40G3 : ℕ := kernel_nat% (panelSumNat 40 3 oballPanelOutP40)

/-- The literal of the block `3` of panel `40` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP40G3 :
    (oballPanelSumP40G3 : ℤ) = panelSumInt 40 3 oballPanelOutP40 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `40`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP40G4 : ℕ := kernel_nat% (panelSumNat 40 4 oballPanelOutP40)

/-- The literal of the block `4` of panel `40` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP40G4 :
    (oballPanelSumP40G4 : ℤ) = panelSumInt 40 4 oballPanelOutP40 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `40`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP40 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP40G0, oballPanelSumP40G1, oballPanelSumP40G2, oballPanelSumP40G3,
    oballPanelSumP40G4] g 0

/-- **The sums of the rule on panel `40`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 40` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP40 : ∀ g < 5, (oballPanelSumsP40 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 40 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 40 g fun i hi ↦ (oballPanelChecksP40 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP40G0, oballPanelSumEqP40G1, oballPanelSumEqP40G2,
    oballPanelSumEqP40G3, oballPanelSumEqP40G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
