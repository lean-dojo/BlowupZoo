/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P46Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P46Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P46Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P46Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P46Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P46Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P46Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P46Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `46`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `46` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP46` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP46` (one example): `NodeChecks 46 i (oballPanelOutP46 i)` for `i < 32`.
* `oballPanelSumP46G<g>`, `oballPanelSumEqP46G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP46`, `oballPanelPairSumP46` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 46` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 46` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP46N<i>G<g>`,
`oballOutputP46N<i>` of the node modules `P46Q0.lean` to `P46Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `46`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP46 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP46N0, oballOutP46N1, oballOutP46N2, oballOutP46N3, oballOutP46N4,
    oballOutP46N5, oballOutP46N6, oballOutP46N7, oballOutP46N8, oballOutP46N9,
    oballOutP46N10, oballOutP46N11, oballOutP46N12, oballOutP46N13, oballOutP46N14,
    oballOutP46N15, oballOutP46N16, oballOutP46N17, oballOutP46N18, oballOutP46N19,
    oballOutP46N20, oballOutP46N21, oballOutP46N22, oballOutP46N23, oballOutP46N24,
    oballOutP46N25, oballOutP46N26, oballOutP46N27, oballOutP46N28, oballOutP46N29,
    oballOutP46N30, oballOutP46N31] i 0

/-- **Every node of panel `46` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP46 : ∀ i < 32, NodeChecks 46 i (oballPanelOutP46 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 46) rfl oballGroupP46N0G0 oballGroupP46N0G1 oballGroupP46N0G2
      oballGroupP46N0G3 oballGroupP46N0G4 oballOutputP46N0,
    nodeChecks_of_five (s := nodeShift 46) rfl oballGroupP46N1G0 oballGroupP46N1G1 oballGroupP46N1G2
      oballGroupP46N1G3 oballGroupP46N1G4 oballOutputP46N1,
    nodeChecks_of_five (s := nodeShift 46) rfl oballGroupP46N2G0 oballGroupP46N2G1 oballGroupP46N2G2
      oballGroupP46N2G3 oballGroupP46N2G4 oballOutputP46N2,
    nodeChecks_of_five (s := nodeShift 46) rfl oballGroupP46N3G0 oballGroupP46N3G1 oballGroupP46N3G2
      oballGroupP46N3G3 oballGroupP46N3G4 oballOutputP46N3,
    nodeChecks_of_five (s := nodeShift 46) rfl oballGroupP46N4G0 oballGroupP46N4G1 oballGroupP46N4G2
      oballGroupP46N4G3 oballGroupP46N4G4 oballOutputP46N4,
    nodeChecks_of_five (s := nodeShift 46) rfl oballGroupP46N5G0 oballGroupP46N5G1 oballGroupP46N5G2
      oballGroupP46N5G3 oballGroupP46N5G4 oballOutputP46N5,
    nodeChecks_of_five (s := nodeShift 46) rfl oballGroupP46N6G0 oballGroupP46N6G1 oballGroupP46N6G2
      oballGroupP46N6G3 oballGroupP46N6G4 oballOutputP46N6,
    nodeChecks_of_five (s := nodeShift 46) rfl oballGroupP46N7G0 oballGroupP46N7G1 oballGroupP46N7G2
      oballGroupP46N7G3 oballGroupP46N7G4 oballOutputP46N7,
    nodeChecks_of_five (s := nodeShift 46) rfl oballGroupP46N8G0 oballGroupP46N8G1 oballGroupP46N8G2
      oballGroupP46N8G3 oballGroupP46N8G4 oballOutputP46N8,
    nodeChecks_of_five (s := nodeShift 46) rfl oballGroupP46N9G0 oballGroupP46N9G1 oballGroupP46N9G2
      oballGroupP46N9G3 oballGroupP46N9G4 oballOutputP46N9,
    nodeChecks_of_five (s := nodeShift 46) rfl oballGroupP46N10G0 oballGroupP46N10G1
      oballGroupP46N10G2 oballGroupP46N10G3 oballGroupP46N10G4 oballOutputP46N10,
    nodeChecks_of_five (s := nodeShift 46) rfl oballGroupP46N11G0 oballGroupP46N11G1
      oballGroupP46N11G2 oballGroupP46N11G3 oballGroupP46N11G4 oballOutputP46N11,
    nodeChecks_of_five (s := nodeShift 46) rfl oballGroupP46N12G0 oballGroupP46N12G1
      oballGroupP46N12G2 oballGroupP46N12G3 oballGroupP46N12G4 oballOutputP46N12,
    nodeChecks_of_five (s := nodeShift 46) rfl oballGroupP46N13G0 oballGroupP46N13G1
      oballGroupP46N13G2 oballGroupP46N13G3 oballGroupP46N13G4 oballOutputP46N13,
    nodeChecks_of_five (s := nodeShift 46) rfl oballGroupP46N14G0 oballGroupP46N14G1
      oballGroupP46N14G2 oballGroupP46N14G3 oballGroupP46N14G4 oballOutputP46N14,
    nodeChecks_of_five (s := nodeShift 46) rfl oballGroupP46N15G0 oballGroupP46N15G1
      oballGroupP46N15G2 oballGroupP46N15G3 oballGroupP46N15G4 oballOutputP46N15,
    nodeChecks_of_five (s := nodeShift 46) rfl oballGroupP46N16G0 oballGroupP46N16G1
      oballGroupP46N16G2 oballGroupP46N16G3 oballGroupP46N16G4 oballOutputP46N16,
    nodeChecks_of_five (s := nodeShift 46) rfl oballGroupP46N17G0 oballGroupP46N17G1
      oballGroupP46N17G2 oballGroupP46N17G3 oballGroupP46N17G4 oballOutputP46N17,
    nodeChecks_of_five (s := nodeShift 46) rfl oballGroupP46N18G0 oballGroupP46N18G1
      oballGroupP46N18G2 oballGroupP46N18G3 oballGroupP46N18G4 oballOutputP46N18,
    nodeChecks_of_five (s := nodeShift 46) rfl oballGroupP46N19G0 oballGroupP46N19G1
      oballGroupP46N19G2 oballGroupP46N19G3 oballGroupP46N19G4 oballOutputP46N19,
    nodeChecks_of_five (s := nodeShift 46) rfl oballGroupP46N20G0 oballGroupP46N20G1
      oballGroupP46N20G2 oballGroupP46N20G3 oballGroupP46N20G4 oballOutputP46N20,
    nodeChecks_of_five (s := nodeShift 46) rfl oballGroupP46N21G0 oballGroupP46N21G1
      oballGroupP46N21G2 oballGroupP46N21G3 oballGroupP46N21G4 oballOutputP46N21,
    nodeChecks_of_five (s := nodeShift 46) rfl oballGroupP46N22G0 oballGroupP46N22G1
      oballGroupP46N22G2 oballGroupP46N22G3 oballGroupP46N22G4 oballOutputP46N22,
    nodeChecks_of_five (s := nodeShift 46) rfl oballGroupP46N23G0 oballGroupP46N23G1
      oballGroupP46N23G2 oballGroupP46N23G3 oballGroupP46N23G4 oballOutputP46N23,
    nodeChecks_of_five (s := nodeShift 46) rfl oballGroupP46N24G0 oballGroupP46N24G1
      oballGroupP46N24G2 oballGroupP46N24G3 oballGroupP46N24G4 oballOutputP46N24,
    nodeChecks_of_five (s := nodeShift 46) rfl oballGroupP46N25G0 oballGroupP46N25G1
      oballGroupP46N25G2 oballGroupP46N25G3 oballGroupP46N25G4 oballOutputP46N25,
    nodeChecks_of_five (s := nodeShift 46) rfl oballGroupP46N26G0 oballGroupP46N26G1
      oballGroupP46N26G2 oballGroupP46N26G3 oballGroupP46N26G4 oballOutputP46N26,
    nodeChecks_of_five (s := nodeShift 46) rfl oballGroupP46N27G0 oballGroupP46N27G1
      oballGroupP46N27G2 oballGroupP46N27G3 oballGroupP46N27G4 oballOutputP46N27,
    nodeChecks_of_five (s := nodeShift 46) rfl oballGroupP46N28G0 oballGroupP46N28G1
      oballGroupP46N28G2 oballGroupP46N28G3 oballGroupP46N28G4 oballOutputP46N28,
    nodeChecks_of_five (s := nodeShift 46) rfl oballGroupP46N29G0 oballGroupP46N29G1
      oballGroupP46N29G2 oballGroupP46N29G3 oballGroupP46N29G4 oballOutputP46N29,
    nodeChecks_of_five (s := nodeShift 46) rfl oballGroupP46N30G0 oballGroupP46N30G1
      oballGroupP46N30G2 oballGroupP46N30G3 oballGroupP46N30G4 oballOutputP46N30,
    nodeChecks_of_five (s := nodeShift 46) rfl oballGroupP46N31G0 oballGroupP46N31G1
      oballGroupP46N31G2 oballGroupP46N31G3 oballGroupP46N31G4 oballOutputP46N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `46`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP46G0 : ℕ := kernel_nat% (panelSumNat 46 0 oballPanelOutP46)

/-- The literal of the block `0` of panel `46` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP46G0 :
    (oballPanelSumP46G0 : ℤ) = panelSumInt 46 0 oballPanelOutP46 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `46`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP46G1 : ℕ := kernel_nat% (panelSumNat 46 1 oballPanelOutP46)

/-- The literal of the block `1` of panel `46` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP46G1 :
    (oballPanelSumP46G1 : ℤ) = panelSumInt 46 1 oballPanelOutP46 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `46`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP46G2 : ℕ := kernel_nat% (panelSumNat 46 2 oballPanelOutP46)

/-- The literal of the block `2` of panel `46` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP46G2 :
    (oballPanelSumP46G2 : ℤ) = panelSumInt 46 2 oballPanelOutP46 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `46`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP46G3 : ℕ := kernel_nat% (panelSumNat 46 3 oballPanelOutP46)

/-- The literal of the block `3` of panel `46` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP46G3 :
    (oballPanelSumP46G3 : ℤ) = panelSumInt 46 3 oballPanelOutP46 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `46`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP46G4 : ℕ := kernel_nat% (panelSumNat 46 4 oballPanelOutP46)

/-- The literal of the block `4` of panel `46` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP46G4 :
    (oballPanelSumP46G4 : ℤ) = panelSumInt 46 4 oballPanelOutP46 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `46`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP46 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP46G0, oballPanelSumP46G1, oballPanelSumP46G2, oballPanelSumP46G3,
    oballPanelSumP46G4] g 0

/-- **The sums of the rule on panel `46`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 46` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP46 : ∀ g < 5, (oballPanelSumsP46 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 46 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 46 g fun i hi ↦ (oballPanelChecksP46 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP46G0, oballPanelSumEqP46G1, oballPanelSumEqP46G2,
    oballPanelSumEqP46G3, oballPanelSumEqP46G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
