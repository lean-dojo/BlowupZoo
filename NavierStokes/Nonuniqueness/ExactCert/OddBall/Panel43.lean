/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P43Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P43Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P43Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P43Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P43Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P43Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P43Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P43Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `43`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `43` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP43` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP43` (one example): `NodeChecks 43 i (oballPanelOutP43 i)` for `i < 32`.
* `oballPanelSumP43G<g>`, `oballPanelSumEqP43G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP43`, `oballPanelPairSumP43` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 43` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 43` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP43N<i>G<g>`,
`oballOutputP43N<i>` of the node modules `P43Q0.lean` to `P43Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `43`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP43 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP43N0, oballOutP43N1, oballOutP43N2, oballOutP43N3, oballOutP43N4,
    oballOutP43N5, oballOutP43N6, oballOutP43N7, oballOutP43N8, oballOutP43N9,
    oballOutP43N10, oballOutP43N11, oballOutP43N12, oballOutP43N13, oballOutP43N14,
    oballOutP43N15, oballOutP43N16, oballOutP43N17, oballOutP43N18, oballOutP43N19,
    oballOutP43N20, oballOutP43N21, oballOutP43N22, oballOutP43N23, oballOutP43N24,
    oballOutP43N25, oballOutP43N26, oballOutP43N27, oballOutP43N28, oballOutP43N29,
    oballOutP43N30, oballOutP43N31] i 0

/-- **Every node of panel `43` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP43 : ∀ i < 32, NodeChecks 43 i (oballPanelOutP43 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 43) rfl oballGroupP43N0G0 oballGroupP43N0G1 oballGroupP43N0G2
      oballGroupP43N0G3 oballGroupP43N0G4 oballOutputP43N0,
    nodeChecks_of_five (s := nodeShift 43) rfl oballGroupP43N1G0 oballGroupP43N1G1 oballGroupP43N1G2
      oballGroupP43N1G3 oballGroupP43N1G4 oballOutputP43N1,
    nodeChecks_of_five (s := nodeShift 43) rfl oballGroupP43N2G0 oballGroupP43N2G1 oballGroupP43N2G2
      oballGroupP43N2G3 oballGroupP43N2G4 oballOutputP43N2,
    nodeChecks_of_five (s := nodeShift 43) rfl oballGroupP43N3G0 oballGroupP43N3G1 oballGroupP43N3G2
      oballGroupP43N3G3 oballGroupP43N3G4 oballOutputP43N3,
    nodeChecks_of_five (s := nodeShift 43) rfl oballGroupP43N4G0 oballGroupP43N4G1 oballGroupP43N4G2
      oballGroupP43N4G3 oballGroupP43N4G4 oballOutputP43N4,
    nodeChecks_of_five (s := nodeShift 43) rfl oballGroupP43N5G0 oballGroupP43N5G1 oballGroupP43N5G2
      oballGroupP43N5G3 oballGroupP43N5G4 oballOutputP43N5,
    nodeChecks_of_five (s := nodeShift 43) rfl oballGroupP43N6G0 oballGroupP43N6G1 oballGroupP43N6G2
      oballGroupP43N6G3 oballGroupP43N6G4 oballOutputP43N6,
    nodeChecks_of_five (s := nodeShift 43) rfl oballGroupP43N7G0 oballGroupP43N7G1 oballGroupP43N7G2
      oballGroupP43N7G3 oballGroupP43N7G4 oballOutputP43N7,
    nodeChecks_of_five (s := nodeShift 43) rfl oballGroupP43N8G0 oballGroupP43N8G1 oballGroupP43N8G2
      oballGroupP43N8G3 oballGroupP43N8G4 oballOutputP43N8,
    nodeChecks_of_five (s := nodeShift 43) rfl oballGroupP43N9G0 oballGroupP43N9G1 oballGroupP43N9G2
      oballGroupP43N9G3 oballGroupP43N9G4 oballOutputP43N9,
    nodeChecks_of_five (s := nodeShift 43) rfl oballGroupP43N10G0 oballGroupP43N10G1
      oballGroupP43N10G2 oballGroupP43N10G3 oballGroupP43N10G4 oballOutputP43N10,
    nodeChecks_of_five (s := nodeShift 43) rfl oballGroupP43N11G0 oballGroupP43N11G1
      oballGroupP43N11G2 oballGroupP43N11G3 oballGroupP43N11G4 oballOutputP43N11,
    nodeChecks_of_five (s := nodeShift 43) rfl oballGroupP43N12G0 oballGroupP43N12G1
      oballGroupP43N12G2 oballGroupP43N12G3 oballGroupP43N12G4 oballOutputP43N12,
    nodeChecks_of_five (s := nodeShift 43) rfl oballGroupP43N13G0 oballGroupP43N13G1
      oballGroupP43N13G2 oballGroupP43N13G3 oballGroupP43N13G4 oballOutputP43N13,
    nodeChecks_of_five (s := nodeShift 43) rfl oballGroupP43N14G0 oballGroupP43N14G1
      oballGroupP43N14G2 oballGroupP43N14G3 oballGroupP43N14G4 oballOutputP43N14,
    nodeChecks_of_five (s := nodeShift 43) rfl oballGroupP43N15G0 oballGroupP43N15G1
      oballGroupP43N15G2 oballGroupP43N15G3 oballGroupP43N15G4 oballOutputP43N15,
    nodeChecks_of_five (s := nodeShift 43) rfl oballGroupP43N16G0 oballGroupP43N16G1
      oballGroupP43N16G2 oballGroupP43N16G3 oballGroupP43N16G4 oballOutputP43N16,
    nodeChecks_of_five (s := nodeShift 43) rfl oballGroupP43N17G0 oballGroupP43N17G1
      oballGroupP43N17G2 oballGroupP43N17G3 oballGroupP43N17G4 oballOutputP43N17,
    nodeChecks_of_five (s := nodeShift 43) rfl oballGroupP43N18G0 oballGroupP43N18G1
      oballGroupP43N18G2 oballGroupP43N18G3 oballGroupP43N18G4 oballOutputP43N18,
    nodeChecks_of_five (s := nodeShift 43) rfl oballGroupP43N19G0 oballGroupP43N19G1
      oballGroupP43N19G2 oballGroupP43N19G3 oballGroupP43N19G4 oballOutputP43N19,
    nodeChecks_of_five (s := nodeShift 43) rfl oballGroupP43N20G0 oballGroupP43N20G1
      oballGroupP43N20G2 oballGroupP43N20G3 oballGroupP43N20G4 oballOutputP43N20,
    nodeChecks_of_five (s := nodeShift 43) rfl oballGroupP43N21G0 oballGroupP43N21G1
      oballGroupP43N21G2 oballGroupP43N21G3 oballGroupP43N21G4 oballOutputP43N21,
    nodeChecks_of_five (s := nodeShift 43) rfl oballGroupP43N22G0 oballGroupP43N22G1
      oballGroupP43N22G2 oballGroupP43N22G3 oballGroupP43N22G4 oballOutputP43N22,
    nodeChecks_of_five (s := nodeShift 43) rfl oballGroupP43N23G0 oballGroupP43N23G1
      oballGroupP43N23G2 oballGroupP43N23G3 oballGroupP43N23G4 oballOutputP43N23,
    nodeChecks_of_five (s := nodeShift 43) rfl oballGroupP43N24G0 oballGroupP43N24G1
      oballGroupP43N24G2 oballGroupP43N24G3 oballGroupP43N24G4 oballOutputP43N24,
    nodeChecks_of_five (s := nodeShift 43) rfl oballGroupP43N25G0 oballGroupP43N25G1
      oballGroupP43N25G2 oballGroupP43N25G3 oballGroupP43N25G4 oballOutputP43N25,
    nodeChecks_of_five (s := nodeShift 43) rfl oballGroupP43N26G0 oballGroupP43N26G1
      oballGroupP43N26G2 oballGroupP43N26G3 oballGroupP43N26G4 oballOutputP43N26,
    nodeChecks_of_five (s := nodeShift 43) rfl oballGroupP43N27G0 oballGroupP43N27G1
      oballGroupP43N27G2 oballGroupP43N27G3 oballGroupP43N27G4 oballOutputP43N27,
    nodeChecks_of_five (s := nodeShift 43) rfl oballGroupP43N28G0 oballGroupP43N28G1
      oballGroupP43N28G2 oballGroupP43N28G3 oballGroupP43N28G4 oballOutputP43N28,
    nodeChecks_of_five (s := nodeShift 43) rfl oballGroupP43N29G0 oballGroupP43N29G1
      oballGroupP43N29G2 oballGroupP43N29G3 oballGroupP43N29G4 oballOutputP43N29,
    nodeChecks_of_five (s := nodeShift 43) rfl oballGroupP43N30G0 oballGroupP43N30G1
      oballGroupP43N30G2 oballGroupP43N30G3 oballGroupP43N30G4 oballOutputP43N30,
    nodeChecks_of_five (s := nodeShift 43) rfl oballGroupP43N31G0 oballGroupP43N31G1
      oballGroupP43N31G2 oballGroupP43N31G3 oballGroupP43N31G4 oballOutputP43N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `43`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP43G0 : ℕ := kernel_nat% (panelSumNat 43 0 oballPanelOutP43)

/-- The literal of the block `0` of panel `43` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP43G0 :
    (oballPanelSumP43G0 : ℤ) = panelSumInt 43 0 oballPanelOutP43 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `43`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP43G1 : ℕ := kernel_nat% (panelSumNat 43 1 oballPanelOutP43)

/-- The literal of the block `1` of panel `43` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP43G1 :
    (oballPanelSumP43G1 : ℤ) = panelSumInt 43 1 oballPanelOutP43 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `43`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP43G2 : ℕ := kernel_nat% (panelSumNat 43 2 oballPanelOutP43)

/-- The literal of the block `2` of panel `43` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP43G2 :
    (oballPanelSumP43G2 : ℤ) = panelSumInt 43 2 oballPanelOutP43 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `43`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP43G3 : ℕ := kernel_nat% (panelSumNat 43 3 oballPanelOutP43)

/-- The literal of the block `3` of panel `43` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP43G3 :
    (oballPanelSumP43G3 : ℤ) = panelSumInt 43 3 oballPanelOutP43 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `43`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP43G4 : ℕ := kernel_nat% (panelSumNat 43 4 oballPanelOutP43)

/-- The literal of the block `4` of panel `43` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP43G4 :
    (oballPanelSumP43G4 : ℤ) = panelSumInt 43 4 oballPanelOutP43 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `43`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP43 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP43G0, oballPanelSumP43G1, oballPanelSumP43G2, oballPanelSumP43G3,
    oballPanelSumP43G4] g 0

/-- **The sums of the rule on panel `43`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 43` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP43 : ∀ g < 5, (oballPanelSumsP43 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 43 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 43 g fun i hi ↦ (oballPanelChecksP43 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP43G0, oballPanelSumEqP43G1, oballPanelSumEqP43G2,
    oballPanelSumEqP43G3, oballPanelSumEqP43G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
