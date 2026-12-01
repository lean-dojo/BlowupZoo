/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P9Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P9Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P9Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P9Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P9Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P9Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P9Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P9Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `9`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `9` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP9` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP9` (one example): `NodeChecks 9 i (oballPanelOutP9 i)` for `i < 32`.
* `oballPanelSumP9G<g>`, `oballPanelSumEqP9G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP9`, `oballPanelPairSumP9` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 9` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 9` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP9N<i>G<g>`,
`oballOutputP9N<i>` of the node modules `P9Q0.lean` to `P9Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `9`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP9 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP9N0, oballOutP9N1, oballOutP9N2, oballOutP9N3, oballOutP9N4, oballOutP9N5,
    oballOutP9N6, oballOutP9N7, oballOutP9N8, oballOutP9N9, oballOutP9N10, oballOutP9N11,
    oballOutP9N12, oballOutP9N13, oballOutP9N14, oballOutP9N15, oballOutP9N16,
    oballOutP9N17, oballOutP9N18, oballOutP9N19, oballOutP9N20, oballOutP9N21,
    oballOutP9N22, oballOutP9N23, oballOutP9N24, oballOutP9N25, oballOutP9N26,
    oballOutP9N27, oballOutP9N28, oballOutP9N29, oballOutP9N30, oballOutP9N31] i 0

/-- **Every node of panel `9` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP9 : ∀ i < 32, NodeChecks 9 i (oballPanelOutP9 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 9) rfl oballGroupP9N0G0 oballGroupP9N0G1 oballGroupP9N0G2
      oballGroupP9N0G3 oballGroupP9N0G4 oballOutputP9N0,
    nodeChecks_of_five (s := nodeShift 9) rfl oballGroupP9N1G0 oballGroupP9N1G1 oballGroupP9N1G2
      oballGroupP9N1G3 oballGroupP9N1G4 oballOutputP9N1,
    nodeChecks_of_five (s := nodeShift 9) rfl oballGroupP9N2G0 oballGroupP9N2G1 oballGroupP9N2G2
      oballGroupP9N2G3 oballGroupP9N2G4 oballOutputP9N2,
    nodeChecks_of_five (s := nodeShift 9) rfl oballGroupP9N3G0 oballGroupP9N3G1 oballGroupP9N3G2
      oballGroupP9N3G3 oballGroupP9N3G4 oballOutputP9N3,
    nodeChecks_of_five (s := nodeShift 9) rfl oballGroupP9N4G0 oballGroupP9N4G1 oballGroupP9N4G2
      oballGroupP9N4G3 oballGroupP9N4G4 oballOutputP9N4,
    nodeChecks_of_five (s := nodeShift 9) rfl oballGroupP9N5G0 oballGroupP9N5G1 oballGroupP9N5G2
      oballGroupP9N5G3 oballGroupP9N5G4 oballOutputP9N5,
    nodeChecks_of_five (s := nodeShift 9) rfl oballGroupP9N6G0 oballGroupP9N6G1 oballGroupP9N6G2
      oballGroupP9N6G3 oballGroupP9N6G4 oballOutputP9N6,
    nodeChecks_of_five (s := nodeShift 9) rfl oballGroupP9N7G0 oballGroupP9N7G1 oballGroupP9N7G2
      oballGroupP9N7G3 oballGroupP9N7G4 oballOutputP9N7,
    nodeChecks_of_five (s := nodeShift 9) rfl oballGroupP9N8G0 oballGroupP9N8G1 oballGroupP9N8G2
      oballGroupP9N8G3 oballGroupP9N8G4 oballOutputP9N8,
    nodeChecks_of_five (s := nodeShift 9) rfl oballGroupP9N9G0 oballGroupP9N9G1 oballGroupP9N9G2
      oballGroupP9N9G3 oballGroupP9N9G4 oballOutputP9N9,
    nodeChecks_of_five (s := nodeShift 9) rfl oballGroupP9N10G0 oballGroupP9N10G1 oballGroupP9N10G2
      oballGroupP9N10G3 oballGroupP9N10G4 oballOutputP9N10,
    nodeChecks_of_five (s := nodeShift 9) rfl oballGroupP9N11G0 oballGroupP9N11G1 oballGroupP9N11G2
      oballGroupP9N11G3 oballGroupP9N11G4 oballOutputP9N11,
    nodeChecks_of_five (s := nodeShift 9) rfl oballGroupP9N12G0 oballGroupP9N12G1 oballGroupP9N12G2
      oballGroupP9N12G3 oballGroupP9N12G4 oballOutputP9N12,
    nodeChecks_of_five (s := nodeShift 9) rfl oballGroupP9N13G0 oballGroupP9N13G1 oballGroupP9N13G2
      oballGroupP9N13G3 oballGroupP9N13G4 oballOutputP9N13,
    nodeChecks_of_five (s := nodeShift 9) rfl oballGroupP9N14G0 oballGroupP9N14G1 oballGroupP9N14G2
      oballGroupP9N14G3 oballGroupP9N14G4 oballOutputP9N14,
    nodeChecks_of_five (s := nodeShift 9) rfl oballGroupP9N15G0 oballGroupP9N15G1 oballGroupP9N15G2
      oballGroupP9N15G3 oballGroupP9N15G4 oballOutputP9N15,
    nodeChecks_of_five (s := nodeShift 9) rfl oballGroupP9N16G0 oballGroupP9N16G1 oballGroupP9N16G2
      oballGroupP9N16G3 oballGroupP9N16G4 oballOutputP9N16,
    nodeChecks_of_five (s := nodeShift 9) rfl oballGroupP9N17G0 oballGroupP9N17G1 oballGroupP9N17G2
      oballGroupP9N17G3 oballGroupP9N17G4 oballOutputP9N17,
    nodeChecks_of_five (s := nodeShift 9) rfl oballGroupP9N18G0 oballGroupP9N18G1 oballGroupP9N18G2
      oballGroupP9N18G3 oballGroupP9N18G4 oballOutputP9N18,
    nodeChecks_of_five (s := nodeShift 9) rfl oballGroupP9N19G0 oballGroupP9N19G1 oballGroupP9N19G2
      oballGroupP9N19G3 oballGroupP9N19G4 oballOutputP9N19,
    nodeChecks_of_five (s := nodeShift 9) rfl oballGroupP9N20G0 oballGroupP9N20G1 oballGroupP9N20G2
      oballGroupP9N20G3 oballGroupP9N20G4 oballOutputP9N20,
    nodeChecks_of_five (s := nodeShift 9) rfl oballGroupP9N21G0 oballGroupP9N21G1 oballGroupP9N21G2
      oballGroupP9N21G3 oballGroupP9N21G4 oballOutputP9N21,
    nodeChecks_of_five (s := nodeShift 9) rfl oballGroupP9N22G0 oballGroupP9N22G1 oballGroupP9N22G2
      oballGroupP9N22G3 oballGroupP9N22G4 oballOutputP9N22,
    nodeChecks_of_five (s := nodeShift 9) rfl oballGroupP9N23G0 oballGroupP9N23G1 oballGroupP9N23G2
      oballGroupP9N23G3 oballGroupP9N23G4 oballOutputP9N23,
    nodeChecks_of_five (s := nodeShift 9) rfl oballGroupP9N24G0 oballGroupP9N24G1 oballGroupP9N24G2
      oballGroupP9N24G3 oballGroupP9N24G4 oballOutputP9N24,
    nodeChecks_of_five (s := nodeShift 9) rfl oballGroupP9N25G0 oballGroupP9N25G1 oballGroupP9N25G2
      oballGroupP9N25G3 oballGroupP9N25G4 oballOutputP9N25,
    nodeChecks_of_five (s := nodeShift 9) rfl oballGroupP9N26G0 oballGroupP9N26G1 oballGroupP9N26G2
      oballGroupP9N26G3 oballGroupP9N26G4 oballOutputP9N26,
    nodeChecks_of_five (s := nodeShift 9) rfl oballGroupP9N27G0 oballGroupP9N27G1 oballGroupP9N27G2
      oballGroupP9N27G3 oballGroupP9N27G4 oballOutputP9N27,
    nodeChecks_of_five (s := nodeShift 9) rfl oballGroupP9N28G0 oballGroupP9N28G1 oballGroupP9N28G2
      oballGroupP9N28G3 oballGroupP9N28G4 oballOutputP9N28,
    nodeChecks_of_five (s := nodeShift 9) rfl oballGroupP9N29G0 oballGroupP9N29G1 oballGroupP9N29G2
      oballGroupP9N29G3 oballGroupP9N29G4 oballOutputP9N29,
    nodeChecks_of_five (s := nodeShift 9) rfl oballGroupP9N30G0 oballGroupP9N30G1 oballGroupP9N30G2
      oballGroupP9N30G3 oballGroupP9N30G4 oballOutputP9N30,
    nodeChecks_of_five (s := nodeShift 9) rfl oballGroupP9N31G0 oballGroupP9N31G1 oballGroupP9N31G2
      oballGroupP9N31G3 oballGroupP9N31G4 oballOutputP9N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `9`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP9G0 : ℕ := kernel_nat% (panelSumNat 9 0 oballPanelOutP9)

/-- The literal of the block `0` of panel `9` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP9G0 :
    (oballPanelSumP9G0 : ℤ) = panelSumInt 9 0 oballPanelOutP9 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `9`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP9G1 : ℕ := kernel_nat% (panelSumNat 9 1 oballPanelOutP9)

/-- The literal of the block `1` of panel `9` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP9G1 :
    (oballPanelSumP9G1 : ℤ) = panelSumInt 9 1 oballPanelOutP9 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `9`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP9G2 : ℕ := kernel_nat% (panelSumNat 9 2 oballPanelOutP9)

/-- The literal of the block `2` of panel `9` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP9G2 :
    (oballPanelSumP9G2 : ℤ) = panelSumInt 9 2 oballPanelOutP9 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `9`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP9G3 : ℕ := kernel_nat% (panelSumNat 9 3 oballPanelOutP9)

/-- The literal of the block `3` of panel `9` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP9G3 :
    (oballPanelSumP9G3 : ℤ) = panelSumInt 9 3 oballPanelOutP9 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `9`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP9G4 : ℕ := kernel_nat% (panelSumNat 9 4 oballPanelOutP9)

/-- The literal of the block `4` of panel `9` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP9G4 :
    (oballPanelSumP9G4 : ℤ) = panelSumInt 9 4 oballPanelOutP9 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `9`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP9 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP9G0, oballPanelSumP9G1, oballPanelSumP9G2, oballPanelSumP9G3,
    oballPanelSumP9G4] g 0

/-- **The sums of the rule on panel `9`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 9` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP9 : ∀ g < 5, (oballPanelSumsP9 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 9 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 9 g fun i hi ↦ (oballPanelChecksP9 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP9G0, oballPanelSumEqP9G1, oballPanelSumEqP9G2, oballPanelSumEqP9G3,
    oballPanelSumEqP9G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
