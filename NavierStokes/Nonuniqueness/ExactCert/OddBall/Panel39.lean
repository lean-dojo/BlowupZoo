/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P39Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P39Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P39Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P39Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P39Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P39Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P39Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P39Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `39`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `39` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP39` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP39` (one example): `NodeChecks 39 i (oballPanelOutP39 i)` for `i < 32`.
* `oballPanelSumP39G<g>`, `oballPanelSumEqP39G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP39`, `oballPanelPairSumP39` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 39` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 39` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP39N<i>G<g>`,
`oballOutputP39N<i>` of the node modules `P39Q0.lean` to `P39Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `39`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP39 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP39N0, oballOutP39N1, oballOutP39N2, oballOutP39N3, oballOutP39N4,
    oballOutP39N5, oballOutP39N6, oballOutP39N7, oballOutP39N8, oballOutP39N9,
    oballOutP39N10, oballOutP39N11, oballOutP39N12, oballOutP39N13, oballOutP39N14,
    oballOutP39N15, oballOutP39N16, oballOutP39N17, oballOutP39N18, oballOutP39N19,
    oballOutP39N20, oballOutP39N21, oballOutP39N22, oballOutP39N23, oballOutP39N24,
    oballOutP39N25, oballOutP39N26, oballOutP39N27, oballOutP39N28, oballOutP39N29,
    oballOutP39N30, oballOutP39N31] i 0

/-- **Every node of panel `39` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP39 : ∀ i < 32, NodeChecks 39 i (oballPanelOutP39 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 39) rfl oballGroupP39N0G0 oballGroupP39N0G1 oballGroupP39N0G2
      oballGroupP39N0G3 oballGroupP39N0G4 oballOutputP39N0,
    nodeChecks_of_five (s := nodeShift 39) rfl oballGroupP39N1G0 oballGroupP39N1G1 oballGroupP39N1G2
      oballGroupP39N1G3 oballGroupP39N1G4 oballOutputP39N1,
    nodeChecks_of_five (s := nodeShift 39) rfl oballGroupP39N2G0 oballGroupP39N2G1 oballGroupP39N2G2
      oballGroupP39N2G3 oballGroupP39N2G4 oballOutputP39N2,
    nodeChecks_of_five (s := nodeShift 39) rfl oballGroupP39N3G0 oballGroupP39N3G1 oballGroupP39N3G2
      oballGroupP39N3G3 oballGroupP39N3G4 oballOutputP39N3,
    nodeChecks_of_five (s := nodeShift 39) rfl oballGroupP39N4G0 oballGroupP39N4G1 oballGroupP39N4G2
      oballGroupP39N4G3 oballGroupP39N4G4 oballOutputP39N4,
    nodeChecks_of_five (s := nodeShift 39) rfl oballGroupP39N5G0 oballGroupP39N5G1 oballGroupP39N5G2
      oballGroupP39N5G3 oballGroupP39N5G4 oballOutputP39N5,
    nodeChecks_of_five (s := nodeShift 39) rfl oballGroupP39N6G0 oballGroupP39N6G1 oballGroupP39N6G2
      oballGroupP39N6G3 oballGroupP39N6G4 oballOutputP39N6,
    nodeChecks_of_five (s := nodeShift 39) rfl oballGroupP39N7G0 oballGroupP39N7G1 oballGroupP39N7G2
      oballGroupP39N7G3 oballGroupP39N7G4 oballOutputP39N7,
    nodeChecks_of_five (s := nodeShift 39) rfl oballGroupP39N8G0 oballGroupP39N8G1 oballGroupP39N8G2
      oballGroupP39N8G3 oballGroupP39N8G4 oballOutputP39N8,
    nodeChecks_of_five (s := nodeShift 39) rfl oballGroupP39N9G0 oballGroupP39N9G1 oballGroupP39N9G2
      oballGroupP39N9G3 oballGroupP39N9G4 oballOutputP39N9,
    nodeChecks_of_five (s := nodeShift 39) rfl oballGroupP39N10G0 oballGroupP39N10G1
      oballGroupP39N10G2 oballGroupP39N10G3 oballGroupP39N10G4 oballOutputP39N10,
    nodeChecks_of_five (s := nodeShift 39) rfl oballGroupP39N11G0 oballGroupP39N11G1
      oballGroupP39N11G2 oballGroupP39N11G3 oballGroupP39N11G4 oballOutputP39N11,
    nodeChecks_of_five (s := nodeShift 39) rfl oballGroupP39N12G0 oballGroupP39N12G1
      oballGroupP39N12G2 oballGroupP39N12G3 oballGroupP39N12G4 oballOutputP39N12,
    nodeChecks_of_five (s := nodeShift 39) rfl oballGroupP39N13G0 oballGroupP39N13G1
      oballGroupP39N13G2 oballGroupP39N13G3 oballGroupP39N13G4 oballOutputP39N13,
    nodeChecks_of_five (s := nodeShift 39) rfl oballGroupP39N14G0 oballGroupP39N14G1
      oballGroupP39N14G2 oballGroupP39N14G3 oballGroupP39N14G4 oballOutputP39N14,
    nodeChecks_of_five (s := nodeShift 39) rfl oballGroupP39N15G0 oballGroupP39N15G1
      oballGroupP39N15G2 oballGroupP39N15G3 oballGroupP39N15G4 oballOutputP39N15,
    nodeChecks_of_five (s := nodeShift 39) rfl oballGroupP39N16G0 oballGroupP39N16G1
      oballGroupP39N16G2 oballGroupP39N16G3 oballGroupP39N16G4 oballOutputP39N16,
    nodeChecks_of_five (s := nodeShift 39) rfl oballGroupP39N17G0 oballGroupP39N17G1
      oballGroupP39N17G2 oballGroupP39N17G3 oballGroupP39N17G4 oballOutputP39N17,
    nodeChecks_of_five (s := nodeShift 39) rfl oballGroupP39N18G0 oballGroupP39N18G1
      oballGroupP39N18G2 oballGroupP39N18G3 oballGroupP39N18G4 oballOutputP39N18,
    nodeChecks_of_five (s := nodeShift 39) rfl oballGroupP39N19G0 oballGroupP39N19G1
      oballGroupP39N19G2 oballGroupP39N19G3 oballGroupP39N19G4 oballOutputP39N19,
    nodeChecks_of_five (s := nodeShift 39) rfl oballGroupP39N20G0 oballGroupP39N20G1
      oballGroupP39N20G2 oballGroupP39N20G3 oballGroupP39N20G4 oballOutputP39N20,
    nodeChecks_of_five (s := nodeShift 39) rfl oballGroupP39N21G0 oballGroupP39N21G1
      oballGroupP39N21G2 oballGroupP39N21G3 oballGroupP39N21G4 oballOutputP39N21,
    nodeChecks_of_five (s := nodeShift 39) rfl oballGroupP39N22G0 oballGroupP39N22G1
      oballGroupP39N22G2 oballGroupP39N22G3 oballGroupP39N22G4 oballOutputP39N22,
    nodeChecks_of_five (s := nodeShift 39) rfl oballGroupP39N23G0 oballGroupP39N23G1
      oballGroupP39N23G2 oballGroupP39N23G3 oballGroupP39N23G4 oballOutputP39N23,
    nodeChecks_of_five (s := nodeShift 39) rfl oballGroupP39N24G0 oballGroupP39N24G1
      oballGroupP39N24G2 oballGroupP39N24G3 oballGroupP39N24G4 oballOutputP39N24,
    nodeChecks_of_five (s := nodeShift 39) rfl oballGroupP39N25G0 oballGroupP39N25G1
      oballGroupP39N25G2 oballGroupP39N25G3 oballGroupP39N25G4 oballOutputP39N25,
    nodeChecks_of_five (s := nodeShift 39) rfl oballGroupP39N26G0 oballGroupP39N26G1
      oballGroupP39N26G2 oballGroupP39N26G3 oballGroupP39N26G4 oballOutputP39N26,
    nodeChecks_of_five (s := nodeShift 39) rfl oballGroupP39N27G0 oballGroupP39N27G1
      oballGroupP39N27G2 oballGroupP39N27G3 oballGroupP39N27G4 oballOutputP39N27,
    nodeChecks_of_five (s := nodeShift 39) rfl oballGroupP39N28G0 oballGroupP39N28G1
      oballGroupP39N28G2 oballGroupP39N28G3 oballGroupP39N28G4 oballOutputP39N28,
    nodeChecks_of_five (s := nodeShift 39) rfl oballGroupP39N29G0 oballGroupP39N29G1
      oballGroupP39N29G2 oballGroupP39N29G3 oballGroupP39N29G4 oballOutputP39N29,
    nodeChecks_of_five (s := nodeShift 39) rfl oballGroupP39N30G0 oballGroupP39N30G1
      oballGroupP39N30G2 oballGroupP39N30G3 oballGroupP39N30G4 oballOutputP39N30,
    nodeChecks_of_five (s := nodeShift 39) rfl oballGroupP39N31G0 oballGroupP39N31G1
      oballGroupP39N31G2 oballGroupP39N31G3 oballGroupP39N31G4 oballOutputP39N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `39`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP39G0 : ℕ := kernel_nat% (panelSumNat 39 0 oballPanelOutP39)

/-- The literal of the block `0` of panel `39` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP39G0 :
    (oballPanelSumP39G0 : ℤ) = panelSumInt 39 0 oballPanelOutP39 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `39`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP39G1 : ℕ := kernel_nat% (panelSumNat 39 1 oballPanelOutP39)

/-- The literal of the block `1` of panel `39` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP39G1 :
    (oballPanelSumP39G1 : ℤ) = panelSumInt 39 1 oballPanelOutP39 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `39`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP39G2 : ℕ := kernel_nat% (panelSumNat 39 2 oballPanelOutP39)

/-- The literal of the block `2` of panel `39` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP39G2 :
    (oballPanelSumP39G2 : ℤ) = panelSumInt 39 2 oballPanelOutP39 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `39`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP39G3 : ℕ := kernel_nat% (panelSumNat 39 3 oballPanelOutP39)

/-- The literal of the block `3` of panel `39` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP39G3 :
    (oballPanelSumP39G3 : ℤ) = panelSumInt 39 3 oballPanelOutP39 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `39`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP39G4 : ℕ := kernel_nat% (panelSumNat 39 4 oballPanelOutP39)

/-- The literal of the block `4` of panel `39` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP39G4 :
    (oballPanelSumP39G4 : ℤ) = panelSumInt 39 4 oballPanelOutP39 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `39`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP39 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP39G0, oballPanelSumP39G1, oballPanelSumP39G2, oballPanelSumP39G3,
    oballPanelSumP39G4] g 0

/-- **The sums of the rule on panel `39`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 39` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP39 : ∀ g < 5, (oballPanelSumsP39 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 39 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 39 g fun i hi ↦ (oballPanelChecksP39 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP39G0, oballPanelSumEqP39G1, oballPanelSumEqP39G2,
    oballPanelSumEqP39G3, oballPanelSumEqP39G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
