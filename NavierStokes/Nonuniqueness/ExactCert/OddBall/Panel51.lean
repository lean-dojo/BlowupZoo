/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P51Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P51Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P51Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P51Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P51Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P51Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P51Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P51Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `51`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `51` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP51` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP51` (one example): `NodeChecks 51 i (oballPanelOutP51 i)` for `i < 32`.
* `oballPanelSumP51G<g>`, `oballPanelSumEqP51G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP51`, `oballPanelPairSumP51` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 51` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 51` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP51N<i>G<g>`,
`oballOutputP51N<i>` of the node modules `P51Q0.lean` to `P51Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `51`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP51 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP51N0, oballOutP51N1, oballOutP51N2, oballOutP51N3, oballOutP51N4,
    oballOutP51N5, oballOutP51N6, oballOutP51N7, oballOutP51N8, oballOutP51N9,
    oballOutP51N10, oballOutP51N11, oballOutP51N12, oballOutP51N13, oballOutP51N14,
    oballOutP51N15, oballOutP51N16, oballOutP51N17, oballOutP51N18, oballOutP51N19,
    oballOutP51N20, oballOutP51N21, oballOutP51N22, oballOutP51N23, oballOutP51N24,
    oballOutP51N25, oballOutP51N26, oballOutP51N27, oballOutP51N28, oballOutP51N29,
    oballOutP51N30, oballOutP51N31] i 0

/-- **Every node of panel `51` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP51 : ∀ i < 32, NodeChecks 51 i (oballPanelOutP51 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 51) rfl oballGroupP51N0G0 oballGroupP51N0G1 oballGroupP51N0G2
      oballGroupP51N0G3 oballGroupP51N0G4 oballOutputP51N0,
    nodeChecks_of_five (s := nodeShift 51) rfl oballGroupP51N1G0 oballGroupP51N1G1 oballGroupP51N1G2
      oballGroupP51N1G3 oballGroupP51N1G4 oballOutputP51N1,
    nodeChecks_of_five (s := nodeShift 51) rfl oballGroupP51N2G0 oballGroupP51N2G1 oballGroupP51N2G2
      oballGroupP51N2G3 oballGroupP51N2G4 oballOutputP51N2,
    nodeChecks_of_five (s := nodeShift 51) rfl oballGroupP51N3G0 oballGroupP51N3G1 oballGroupP51N3G2
      oballGroupP51N3G3 oballGroupP51N3G4 oballOutputP51N3,
    nodeChecks_of_five (s := nodeShift 51) rfl oballGroupP51N4G0 oballGroupP51N4G1 oballGroupP51N4G2
      oballGroupP51N4G3 oballGroupP51N4G4 oballOutputP51N4,
    nodeChecks_of_five (s := nodeShift 51) rfl oballGroupP51N5G0 oballGroupP51N5G1 oballGroupP51N5G2
      oballGroupP51N5G3 oballGroupP51N5G4 oballOutputP51N5,
    nodeChecks_of_five (s := nodeShift 51) rfl oballGroupP51N6G0 oballGroupP51N6G1 oballGroupP51N6G2
      oballGroupP51N6G3 oballGroupP51N6G4 oballOutputP51N6,
    nodeChecks_of_five (s := nodeShift 51) rfl oballGroupP51N7G0 oballGroupP51N7G1 oballGroupP51N7G2
      oballGroupP51N7G3 oballGroupP51N7G4 oballOutputP51N7,
    nodeChecks_of_five (s := nodeShift 51) rfl oballGroupP51N8G0 oballGroupP51N8G1 oballGroupP51N8G2
      oballGroupP51N8G3 oballGroupP51N8G4 oballOutputP51N8,
    nodeChecks_of_five (s := nodeShift 51) rfl oballGroupP51N9G0 oballGroupP51N9G1 oballGroupP51N9G2
      oballGroupP51N9G3 oballGroupP51N9G4 oballOutputP51N9,
    nodeChecks_of_five (s := nodeShift 51) rfl oballGroupP51N10G0 oballGroupP51N10G1
      oballGroupP51N10G2 oballGroupP51N10G3 oballGroupP51N10G4 oballOutputP51N10,
    nodeChecks_of_five (s := nodeShift 51) rfl oballGroupP51N11G0 oballGroupP51N11G1
      oballGroupP51N11G2 oballGroupP51N11G3 oballGroupP51N11G4 oballOutputP51N11,
    nodeChecks_of_five (s := nodeShift 51) rfl oballGroupP51N12G0 oballGroupP51N12G1
      oballGroupP51N12G2 oballGroupP51N12G3 oballGroupP51N12G4 oballOutputP51N12,
    nodeChecks_of_five (s := nodeShift 51) rfl oballGroupP51N13G0 oballGroupP51N13G1
      oballGroupP51N13G2 oballGroupP51N13G3 oballGroupP51N13G4 oballOutputP51N13,
    nodeChecks_of_five (s := nodeShift 51) rfl oballGroupP51N14G0 oballGroupP51N14G1
      oballGroupP51N14G2 oballGroupP51N14G3 oballGroupP51N14G4 oballOutputP51N14,
    nodeChecks_of_five (s := nodeShift 51) rfl oballGroupP51N15G0 oballGroupP51N15G1
      oballGroupP51N15G2 oballGroupP51N15G3 oballGroupP51N15G4 oballOutputP51N15,
    nodeChecks_of_five (s := nodeShift 51) rfl oballGroupP51N16G0 oballGroupP51N16G1
      oballGroupP51N16G2 oballGroupP51N16G3 oballGroupP51N16G4 oballOutputP51N16,
    nodeChecks_of_five (s := nodeShift 51) rfl oballGroupP51N17G0 oballGroupP51N17G1
      oballGroupP51N17G2 oballGroupP51N17G3 oballGroupP51N17G4 oballOutputP51N17,
    nodeChecks_of_five (s := nodeShift 51) rfl oballGroupP51N18G0 oballGroupP51N18G1
      oballGroupP51N18G2 oballGroupP51N18G3 oballGroupP51N18G4 oballOutputP51N18,
    nodeChecks_of_five (s := nodeShift 51) rfl oballGroupP51N19G0 oballGroupP51N19G1
      oballGroupP51N19G2 oballGroupP51N19G3 oballGroupP51N19G4 oballOutputP51N19,
    nodeChecks_of_five (s := nodeShift 51) rfl oballGroupP51N20G0 oballGroupP51N20G1
      oballGroupP51N20G2 oballGroupP51N20G3 oballGroupP51N20G4 oballOutputP51N20,
    nodeChecks_of_five (s := nodeShift 51) rfl oballGroupP51N21G0 oballGroupP51N21G1
      oballGroupP51N21G2 oballGroupP51N21G3 oballGroupP51N21G4 oballOutputP51N21,
    nodeChecks_of_five (s := nodeShift 51) rfl oballGroupP51N22G0 oballGroupP51N22G1
      oballGroupP51N22G2 oballGroupP51N22G3 oballGroupP51N22G4 oballOutputP51N22,
    nodeChecks_of_five (s := nodeShift 51) rfl oballGroupP51N23G0 oballGroupP51N23G1
      oballGroupP51N23G2 oballGroupP51N23G3 oballGroupP51N23G4 oballOutputP51N23,
    nodeChecks_of_five (s := nodeShift 51) rfl oballGroupP51N24G0 oballGroupP51N24G1
      oballGroupP51N24G2 oballGroupP51N24G3 oballGroupP51N24G4 oballOutputP51N24,
    nodeChecks_of_five (s := nodeShift 51) rfl oballGroupP51N25G0 oballGroupP51N25G1
      oballGroupP51N25G2 oballGroupP51N25G3 oballGroupP51N25G4 oballOutputP51N25,
    nodeChecks_of_five (s := nodeShift 51) rfl oballGroupP51N26G0 oballGroupP51N26G1
      oballGroupP51N26G2 oballGroupP51N26G3 oballGroupP51N26G4 oballOutputP51N26,
    nodeChecks_of_five (s := nodeShift 51) rfl oballGroupP51N27G0 oballGroupP51N27G1
      oballGroupP51N27G2 oballGroupP51N27G3 oballGroupP51N27G4 oballOutputP51N27,
    nodeChecks_of_five (s := nodeShift 51) rfl oballGroupP51N28G0 oballGroupP51N28G1
      oballGroupP51N28G2 oballGroupP51N28G3 oballGroupP51N28G4 oballOutputP51N28,
    nodeChecks_of_five (s := nodeShift 51) rfl oballGroupP51N29G0 oballGroupP51N29G1
      oballGroupP51N29G2 oballGroupP51N29G3 oballGroupP51N29G4 oballOutputP51N29,
    nodeChecks_of_five (s := nodeShift 51) rfl oballGroupP51N30G0 oballGroupP51N30G1
      oballGroupP51N30G2 oballGroupP51N30G3 oballGroupP51N30G4 oballOutputP51N30,
    nodeChecks_of_five (s := nodeShift 51) rfl oballGroupP51N31G0 oballGroupP51N31G1
      oballGroupP51N31G2 oballGroupP51N31G3 oballGroupP51N31G4 oballOutputP51N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `51`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP51G0 : ℕ := kernel_nat% (panelSumNat 51 0 oballPanelOutP51)

/-- The literal of the block `0` of panel `51` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP51G0 :
    (oballPanelSumP51G0 : ℤ) = panelSumInt 51 0 oballPanelOutP51 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `51`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP51G1 : ℕ := kernel_nat% (panelSumNat 51 1 oballPanelOutP51)

/-- The literal of the block `1` of panel `51` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP51G1 :
    (oballPanelSumP51G1 : ℤ) = panelSumInt 51 1 oballPanelOutP51 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `51`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP51G2 : ℕ := kernel_nat% (panelSumNat 51 2 oballPanelOutP51)

/-- The literal of the block `2` of panel `51` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP51G2 :
    (oballPanelSumP51G2 : ℤ) = panelSumInt 51 2 oballPanelOutP51 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `51`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP51G3 : ℕ := kernel_nat% (panelSumNat 51 3 oballPanelOutP51)

/-- The literal of the block `3` of panel `51` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP51G3 :
    (oballPanelSumP51G3 : ℤ) = panelSumInt 51 3 oballPanelOutP51 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `51`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP51G4 : ℕ := kernel_nat% (panelSumNat 51 4 oballPanelOutP51)

/-- The literal of the block `4` of panel `51` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP51G4 :
    (oballPanelSumP51G4 : ℤ) = panelSumInt 51 4 oballPanelOutP51 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `51`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP51 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP51G0, oballPanelSumP51G1, oballPanelSumP51G2, oballPanelSumP51G3,
    oballPanelSumP51G4] g 0

/-- **The sums of the rule on panel `51`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 51` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP51 : ∀ g < 5, (oballPanelSumsP51 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 51 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 51 g fun i hi ↦ (oballPanelChecksP51 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP51G0, oballPanelSumEqP51G1, oballPanelSumEqP51G2,
    oballPanelSumEqP51G3, oballPanelSumEqP51G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
