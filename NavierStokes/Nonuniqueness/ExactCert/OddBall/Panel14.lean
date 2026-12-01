/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P14Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P14Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P14Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P14Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P14Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P14Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P14Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P14Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `14`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `14` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP14` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP14` (one example): `NodeChecks 14 i (oballPanelOutP14 i)` for `i < 32`.
* `oballPanelSumP14G<g>`, `oballPanelSumEqP14G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP14`, `oballPanelPairSumP14` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 14` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 14` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP14N<i>G<g>`,
`oballOutputP14N<i>` of the node modules `P14Q0.lean` to `P14Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `14`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP14 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP14N0, oballOutP14N1, oballOutP14N2, oballOutP14N3, oballOutP14N4,
    oballOutP14N5, oballOutP14N6, oballOutP14N7, oballOutP14N8, oballOutP14N9,
    oballOutP14N10, oballOutP14N11, oballOutP14N12, oballOutP14N13, oballOutP14N14,
    oballOutP14N15, oballOutP14N16, oballOutP14N17, oballOutP14N18, oballOutP14N19,
    oballOutP14N20, oballOutP14N21, oballOutP14N22, oballOutP14N23, oballOutP14N24,
    oballOutP14N25, oballOutP14N26, oballOutP14N27, oballOutP14N28, oballOutP14N29,
    oballOutP14N30, oballOutP14N31] i 0

/-- **Every node of panel `14` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP14 : ∀ i < 32, NodeChecks 14 i (oballPanelOutP14 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 14) rfl oballGroupP14N0G0 oballGroupP14N0G1 oballGroupP14N0G2
      oballGroupP14N0G3 oballGroupP14N0G4 oballOutputP14N0,
    nodeChecks_of_five (s := nodeShift 14) rfl oballGroupP14N1G0 oballGroupP14N1G1 oballGroupP14N1G2
      oballGroupP14N1G3 oballGroupP14N1G4 oballOutputP14N1,
    nodeChecks_of_five (s := nodeShift 14) rfl oballGroupP14N2G0 oballGroupP14N2G1 oballGroupP14N2G2
      oballGroupP14N2G3 oballGroupP14N2G4 oballOutputP14N2,
    nodeChecks_of_five (s := nodeShift 14) rfl oballGroupP14N3G0 oballGroupP14N3G1 oballGroupP14N3G2
      oballGroupP14N3G3 oballGroupP14N3G4 oballOutputP14N3,
    nodeChecks_of_five (s := nodeShift 14) rfl oballGroupP14N4G0 oballGroupP14N4G1 oballGroupP14N4G2
      oballGroupP14N4G3 oballGroupP14N4G4 oballOutputP14N4,
    nodeChecks_of_five (s := nodeShift 14) rfl oballGroupP14N5G0 oballGroupP14N5G1 oballGroupP14N5G2
      oballGroupP14N5G3 oballGroupP14N5G4 oballOutputP14N5,
    nodeChecks_of_five (s := nodeShift 14) rfl oballGroupP14N6G0 oballGroupP14N6G1 oballGroupP14N6G2
      oballGroupP14N6G3 oballGroupP14N6G4 oballOutputP14N6,
    nodeChecks_of_five (s := nodeShift 14) rfl oballGroupP14N7G0 oballGroupP14N7G1 oballGroupP14N7G2
      oballGroupP14N7G3 oballGroupP14N7G4 oballOutputP14N7,
    nodeChecks_of_five (s := nodeShift 14) rfl oballGroupP14N8G0 oballGroupP14N8G1 oballGroupP14N8G2
      oballGroupP14N8G3 oballGroupP14N8G4 oballOutputP14N8,
    nodeChecks_of_five (s := nodeShift 14) rfl oballGroupP14N9G0 oballGroupP14N9G1 oballGroupP14N9G2
      oballGroupP14N9G3 oballGroupP14N9G4 oballOutputP14N9,
    nodeChecks_of_five (s := nodeShift 14) rfl oballGroupP14N10G0 oballGroupP14N10G1
      oballGroupP14N10G2 oballGroupP14N10G3 oballGroupP14N10G4 oballOutputP14N10,
    nodeChecks_of_five (s := nodeShift 14) rfl oballGroupP14N11G0 oballGroupP14N11G1
      oballGroupP14N11G2 oballGroupP14N11G3 oballGroupP14N11G4 oballOutputP14N11,
    nodeChecks_of_five (s := nodeShift 14) rfl oballGroupP14N12G0 oballGroupP14N12G1
      oballGroupP14N12G2 oballGroupP14N12G3 oballGroupP14N12G4 oballOutputP14N12,
    nodeChecks_of_five (s := nodeShift 14) rfl oballGroupP14N13G0 oballGroupP14N13G1
      oballGroupP14N13G2 oballGroupP14N13G3 oballGroupP14N13G4 oballOutputP14N13,
    nodeChecks_of_five (s := nodeShift 14) rfl oballGroupP14N14G0 oballGroupP14N14G1
      oballGroupP14N14G2 oballGroupP14N14G3 oballGroupP14N14G4 oballOutputP14N14,
    nodeChecks_of_five (s := nodeShift 14) rfl oballGroupP14N15G0 oballGroupP14N15G1
      oballGroupP14N15G2 oballGroupP14N15G3 oballGroupP14N15G4 oballOutputP14N15,
    nodeChecks_of_five (s := nodeShift 14) rfl oballGroupP14N16G0 oballGroupP14N16G1
      oballGroupP14N16G2 oballGroupP14N16G3 oballGroupP14N16G4 oballOutputP14N16,
    nodeChecks_of_five (s := nodeShift 14) rfl oballGroupP14N17G0 oballGroupP14N17G1
      oballGroupP14N17G2 oballGroupP14N17G3 oballGroupP14N17G4 oballOutputP14N17,
    nodeChecks_of_five (s := nodeShift 14) rfl oballGroupP14N18G0 oballGroupP14N18G1
      oballGroupP14N18G2 oballGroupP14N18G3 oballGroupP14N18G4 oballOutputP14N18,
    nodeChecks_of_five (s := nodeShift 14) rfl oballGroupP14N19G0 oballGroupP14N19G1
      oballGroupP14N19G2 oballGroupP14N19G3 oballGroupP14N19G4 oballOutputP14N19,
    nodeChecks_of_five (s := nodeShift 14) rfl oballGroupP14N20G0 oballGroupP14N20G1
      oballGroupP14N20G2 oballGroupP14N20G3 oballGroupP14N20G4 oballOutputP14N20,
    nodeChecks_of_five (s := nodeShift 14) rfl oballGroupP14N21G0 oballGroupP14N21G1
      oballGroupP14N21G2 oballGroupP14N21G3 oballGroupP14N21G4 oballOutputP14N21,
    nodeChecks_of_five (s := nodeShift 14) rfl oballGroupP14N22G0 oballGroupP14N22G1
      oballGroupP14N22G2 oballGroupP14N22G3 oballGroupP14N22G4 oballOutputP14N22,
    nodeChecks_of_five (s := nodeShift 14) rfl oballGroupP14N23G0 oballGroupP14N23G1
      oballGroupP14N23G2 oballGroupP14N23G3 oballGroupP14N23G4 oballOutputP14N23,
    nodeChecks_of_five (s := nodeShift 14) rfl oballGroupP14N24G0 oballGroupP14N24G1
      oballGroupP14N24G2 oballGroupP14N24G3 oballGroupP14N24G4 oballOutputP14N24,
    nodeChecks_of_five (s := nodeShift 14) rfl oballGroupP14N25G0 oballGroupP14N25G1
      oballGroupP14N25G2 oballGroupP14N25G3 oballGroupP14N25G4 oballOutputP14N25,
    nodeChecks_of_five (s := nodeShift 14) rfl oballGroupP14N26G0 oballGroupP14N26G1
      oballGroupP14N26G2 oballGroupP14N26G3 oballGroupP14N26G4 oballOutputP14N26,
    nodeChecks_of_five (s := nodeShift 14) rfl oballGroupP14N27G0 oballGroupP14N27G1
      oballGroupP14N27G2 oballGroupP14N27G3 oballGroupP14N27G4 oballOutputP14N27,
    nodeChecks_of_five (s := nodeShift 14) rfl oballGroupP14N28G0 oballGroupP14N28G1
      oballGroupP14N28G2 oballGroupP14N28G3 oballGroupP14N28G4 oballOutputP14N28,
    nodeChecks_of_five (s := nodeShift 14) rfl oballGroupP14N29G0 oballGroupP14N29G1
      oballGroupP14N29G2 oballGroupP14N29G3 oballGroupP14N29G4 oballOutputP14N29,
    nodeChecks_of_five (s := nodeShift 14) rfl oballGroupP14N30G0 oballGroupP14N30G1
      oballGroupP14N30G2 oballGroupP14N30G3 oballGroupP14N30G4 oballOutputP14N30,
    nodeChecks_of_five (s := nodeShift 14) rfl oballGroupP14N31G0 oballGroupP14N31G1
      oballGroupP14N31G2 oballGroupP14N31G3 oballGroupP14N31G4 oballOutputP14N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `14`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP14G0 : ℕ := kernel_nat% (panelSumNat 14 0 oballPanelOutP14)

/-- The literal of the block `0` of panel `14` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP14G0 :
    (oballPanelSumP14G0 : ℤ) = panelSumInt 14 0 oballPanelOutP14 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `14`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP14G1 : ℕ := kernel_nat% (panelSumNat 14 1 oballPanelOutP14)

/-- The literal of the block `1` of panel `14` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP14G1 :
    (oballPanelSumP14G1 : ℤ) = panelSumInt 14 1 oballPanelOutP14 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `14`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP14G2 : ℕ := kernel_nat% (panelSumNat 14 2 oballPanelOutP14)

/-- The literal of the block `2` of panel `14` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP14G2 :
    (oballPanelSumP14G2 : ℤ) = panelSumInt 14 2 oballPanelOutP14 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `14`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP14G3 : ℕ := kernel_nat% (panelSumNat 14 3 oballPanelOutP14)

/-- The literal of the block `3` of panel `14` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP14G3 :
    (oballPanelSumP14G3 : ℤ) = panelSumInt 14 3 oballPanelOutP14 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `14`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP14G4 : ℕ := kernel_nat% (panelSumNat 14 4 oballPanelOutP14)

/-- The literal of the block `4` of panel `14` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP14G4 :
    (oballPanelSumP14G4 : ℤ) = panelSumInt 14 4 oballPanelOutP14 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `14`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP14 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP14G0, oballPanelSumP14G1, oballPanelSumP14G2, oballPanelSumP14G3,
    oballPanelSumP14G4] g 0

/-- **The sums of the rule on panel `14`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 14` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP14 : ∀ g < 5, (oballPanelSumsP14 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 14 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 14 g fun i hi ↦ (oballPanelChecksP14 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP14G0, oballPanelSumEqP14G1, oballPanelSumEqP14G2,
    oballPanelSumEqP14G3, oballPanelSumEqP14G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
