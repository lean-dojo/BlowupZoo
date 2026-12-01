/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P45Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P45Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P45Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P45Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P45Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P45Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P45Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P45Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `45`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `45` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP45` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP45` (one example): `NodeChecks 45 i (oballPanelOutP45 i)` for `i < 32`.
* `oballPanelSumP45G<g>`, `oballPanelSumEqP45G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP45`, `oballPanelPairSumP45` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 45` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 45` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP45N<i>G<g>`,
`oballOutputP45N<i>` of the node modules `P45Q0.lean` to `P45Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `45`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP45 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP45N0, oballOutP45N1, oballOutP45N2, oballOutP45N3, oballOutP45N4,
    oballOutP45N5, oballOutP45N6, oballOutP45N7, oballOutP45N8, oballOutP45N9,
    oballOutP45N10, oballOutP45N11, oballOutP45N12, oballOutP45N13, oballOutP45N14,
    oballOutP45N15, oballOutP45N16, oballOutP45N17, oballOutP45N18, oballOutP45N19,
    oballOutP45N20, oballOutP45N21, oballOutP45N22, oballOutP45N23, oballOutP45N24,
    oballOutP45N25, oballOutP45N26, oballOutP45N27, oballOutP45N28, oballOutP45N29,
    oballOutP45N30, oballOutP45N31] i 0

/-- **Every node of panel `45` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP45 : ∀ i < 32, NodeChecks 45 i (oballPanelOutP45 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 45) rfl oballGroupP45N0G0 oballGroupP45N0G1 oballGroupP45N0G2
      oballGroupP45N0G3 oballGroupP45N0G4 oballOutputP45N0,
    nodeChecks_of_five (s := nodeShift 45) rfl oballGroupP45N1G0 oballGroupP45N1G1 oballGroupP45N1G2
      oballGroupP45N1G3 oballGroupP45N1G4 oballOutputP45N1,
    nodeChecks_of_five (s := nodeShift 45) rfl oballGroupP45N2G0 oballGroupP45N2G1 oballGroupP45N2G2
      oballGroupP45N2G3 oballGroupP45N2G4 oballOutputP45N2,
    nodeChecks_of_five (s := nodeShift 45) rfl oballGroupP45N3G0 oballGroupP45N3G1 oballGroupP45N3G2
      oballGroupP45N3G3 oballGroupP45N3G4 oballOutputP45N3,
    nodeChecks_of_five (s := nodeShift 45) rfl oballGroupP45N4G0 oballGroupP45N4G1 oballGroupP45N4G2
      oballGroupP45N4G3 oballGroupP45N4G4 oballOutputP45N4,
    nodeChecks_of_five (s := nodeShift 45) rfl oballGroupP45N5G0 oballGroupP45N5G1 oballGroupP45N5G2
      oballGroupP45N5G3 oballGroupP45N5G4 oballOutputP45N5,
    nodeChecks_of_five (s := nodeShift 45) rfl oballGroupP45N6G0 oballGroupP45N6G1 oballGroupP45N6G2
      oballGroupP45N6G3 oballGroupP45N6G4 oballOutputP45N6,
    nodeChecks_of_five (s := nodeShift 45) rfl oballGroupP45N7G0 oballGroupP45N7G1 oballGroupP45N7G2
      oballGroupP45N7G3 oballGroupP45N7G4 oballOutputP45N7,
    nodeChecks_of_five (s := nodeShift 45) rfl oballGroupP45N8G0 oballGroupP45N8G1 oballGroupP45N8G2
      oballGroupP45N8G3 oballGroupP45N8G4 oballOutputP45N8,
    nodeChecks_of_five (s := nodeShift 45) rfl oballGroupP45N9G0 oballGroupP45N9G1 oballGroupP45N9G2
      oballGroupP45N9G3 oballGroupP45N9G4 oballOutputP45N9,
    nodeChecks_of_five (s := nodeShift 45) rfl oballGroupP45N10G0 oballGroupP45N10G1
      oballGroupP45N10G2 oballGroupP45N10G3 oballGroupP45N10G4 oballOutputP45N10,
    nodeChecks_of_five (s := nodeShift 45) rfl oballGroupP45N11G0 oballGroupP45N11G1
      oballGroupP45N11G2 oballGroupP45N11G3 oballGroupP45N11G4 oballOutputP45N11,
    nodeChecks_of_five (s := nodeShift 45) rfl oballGroupP45N12G0 oballGroupP45N12G1
      oballGroupP45N12G2 oballGroupP45N12G3 oballGroupP45N12G4 oballOutputP45N12,
    nodeChecks_of_five (s := nodeShift 45) rfl oballGroupP45N13G0 oballGroupP45N13G1
      oballGroupP45N13G2 oballGroupP45N13G3 oballGroupP45N13G4 oballOutputP45N13,
    nodeChecks_of_five (s := nodeShift 45) rfl oballGroupP45N14G0 oballGroupP45N14G1
      oballGroupP45N14G2 oballGroupP45N14G3 oballGroupP45N14G4 oballOutputP45N14,
    nodeChecks_of_five (s := nodeShift 45) rfl oballGroupP45N15G0 oballGroupP45N15G1
      oballGroupP45N15G2 oballGroupP45N15G3 oballGroupP45N15G4 oballOutputP45N15,
    nodeChecks_of_five (s := nodeShift 45) rfl oballGroupP45N16G0 oballGroupP45N16G1
      oballGroupP45N16G2 oballGroupP45N16G3 oballGroupP45N16G4 oballOutputP45N16,
    nodeChecks_of_five (s := nodeShift 45) rfl oballGroupP45N17G0 oballGroupP45N17G1
      oballGroupP45N17G2 oballGroupP45N17G3 oballGroupP45N17G4 oballOutputP45N17,
    nodeChecks_of_five (s := nodeShift 45) rfl oballGroupP45N18G0 oballGroupP45N18G1
      oballGroupP45N18G2 oballGroupP45N18G3 oballGroupP45N18G4 oballOutputP45N18,
    nodeChecks_of_five (s := nodeShift 45) rfl oballGroupP45N19G0 oballGroupP45N19G1
      oballGroupP45N19G2 oballGroupP45N19G3 oballGroupP45N19G4 oballOutputP45N19,
    nodeChecks_of_five (s := nodeShift 45) rfl oballGroupP45N20G0 oballGroupP45N20G1
      oballGroupP45N20G2 oballGroupP45N20G3 oballGroupP45N20G4 oballOutputP45N20,
    nodeChecks_of_five (s := nodeShift 45) rfl oballGroupP45N21G0 oballGroupP45N21G1
      oballGroupP45N21G2 oballGroupP45N21G3 oballGroupP45N21G4 oballOutputP45N21,
    nodeChecks_of_five (s := nodeShift 45) rfl oballGroupP45N22G0 oballGroupP45N22G1
      oballGroupP45N22G2 oballGroupP45N22G3 oballGroupP45N22G4 oballOutputP45N22,
    nodeChecks_of_five (s := nodeShift 45) rfl oballGroupP45N23G0 oballGroupP45N23G1
      oballGroupP45N23G2 oballGroupP45N23G3 oballGroupP45N23G4 oballOutputP45N23,
    nodeChecks_of_five (s := nodeShift 45) rfl oballGroupP45N24G0 oballGroupP45N24G1
      oballGroupP45N24G2 oballGroupP45N24G3 oballGroupP45N24G4 oballOutputP45N24,
    nodeChecks_of_five (s := nodeShift 45) rfl oballGroupP45N25G0 oballGroupP45N25G1
      oballGroupP45N25G2 oballGroupP45N25G3 oballGroupP45N25G4 oballOutputP45N25,
    nodeChecks_of_five (s := nodeShift 45) rfl oballGroupP45N26G0 oballGroupP45N26G1
      oballGroupP45N26G2 oballGroupP45N26G3 oballGroupP45N26G4 oballOutputP45N26,
    nodeChecks_of_five (s := nodeShift 45) rfl oballGroupP45N27G0 oballGroupP45N27G1
      oballGroupP45N27G2 oballGroupP45N27G3 oballGroupP45N27G4 oballOutputP45N27,
    nodeChecks_of_five (s := nodeShift 45) rfl oballGroupP45N28G0 oballGroupP45N28G1
      oballGroupP45N28G2 oballGroupP45N28G3 oballGroupP45N28G4 oballOutputP45N28,
    nodeChecks_of_five (s := nodeShift 45) rfl oballGroupP45N29G0 oballGroupP45N29G1
      oballGroupP45N29G2 oballGroupP45N29G3 oballGroupP45N29G4 oballOutputP45N29,
    nodeChecks_of_five (s := nodeShift 45) rfl oballGroupP45N30G0 oballGroupP45N30G1
      oballGroupP45N30G2 oballGroupP45N30G3 oballGroupP45N30G4 oballOutputP45N30,
    nodeChecks_of_five (s := nodeShift 45) rfl oballGroupP45N31G0 oballGroupP45N31G1
      oballGroupP45N31G2 oballGroupP45N31G3 oballGroupP45N31G4 oballOutputP45N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `45`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP45G0 : ℕ := kernel_nat% (panelSumNat 45 0 oballPanelOutP45)

/-- The literal of the block `0` of panel `45` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP45G0 :
    (oballPanelSumP45G0 : ℤ) = panelSumInt 45 0 oballPanelOutP45 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `45`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP45G1 : ℕ := kernel_nat% (panelSumNat 45 1 oballPanelOutP45)

/-- The literal of the block `1` of panel `45` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP45G1 :
    (oballPanelSumP45G1 : ℤ) = panelSumInt 45 1 oballPanelOutP45 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `45`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP45G2 : ℕ := kernel_nat% (panelSumNat 45 2 oballPanelOutP45)

/-- The literal of the block `2` of panel `45` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP45G2 :
    (oballPanelSumP45G2 : ℤ) = panelSumInt 45 2 oballPanelOutP45 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `45`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP45G3 : ℕ := kernel_nat% (panelSumNat 45 3 oballPanelOutP45)

/-- The literal of the block `3` of panel `45` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP45G3 :
    (oballPanelSumP45G3 : ℤ) = panelSumInt 45 3 oballPanelOutP45 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `45`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP45G4 : ℕ := kernel_nat% (panelSumNat 45 4 oballPanelOutP45)

/-- The literal of the block `4` of panel `45` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP45G4 :
    (oballPanelSumP45G4 : ℤ) = panelSumInt 45 4 oballPanelOutP45 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `45`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP45 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP45G0, oballPanelSumP45G1, oballPanelSumP45G2, oballPanelSumP45G3,
    oballPanelSumP45G4] g 0

/-- **The sums of the rule on panel `45`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 45` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP45 : ∀ g < 5, (oballPanelSumsP45 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 45 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 45 g fun i hi ↦ (oballPanelChecksP45 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP45G0, oballPanelSumEqP45G1, oballPanelSumEqP45G2,
    oballPanelSumEqP45G3, oballPanelSumEqP45G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
