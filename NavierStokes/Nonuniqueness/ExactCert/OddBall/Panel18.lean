/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P18Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P18Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P18Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P18Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P18Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P18Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P18Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P18Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `18`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `18` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP18` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP18` (one example): `NodeChecks 18 i (oballPanelOutP18 i)` for `i < 32`.
* `oballPanelSumP18G<g>`, `oballPanelSumEqP18G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP18`, `oballPanelPairSumP18` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 18` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 18` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP18N<i>G<g>`,
`oballOutputP18N<i>` of the node modules `P18Q0.lean` to `P18Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `18`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP18 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP18N0, oballOutP18N1, oballOutP18N2, oballOutP18N3, oballOutP18N4,
    oballOutP18N5, oballOutP18N6, oballOutP18N7, oballOutP18N8, oballOutP18N9,
    oballOutP18N10, oballOutP18N11, oballOutP18N12, oballOutP18N13, oballOutP18N14,
    oballOutP18N15, oballOutP18N16, oballOutP18N17, oballOutP18N18, oballOutP18N19,
    oballOutP18N20, oballOutP18N21, oballOutP18N22, oballOutP18N23, oballOutP18N24,
    oballOutP18N25, oballOutP18N26, oballOutP18N27, oballOutP18N28, oballOutP18N29,
    oballOutP18N30, oballOutP18N31] i 0

/-- **Every node of panel `18` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP18 : ∀ i < 32, NodeChecks 18 i (oballPanelOutP18 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 18) rfl oballGroupP18N0G0 oballGroupP18N0G1 oballGroupP18N0G2
      oballGroupP18N0G3 oballGroupP18N0G4 oballOutputP18N0,
    nodeChecks_of_five (s := nodeShift 18) rfl oballGroupP18N1G0 oballGroupP18N1G1 oballGroupP18N1G2
      oballGroupP18N1G3 oballGroupP18N1G4 oballOutputP18N1,
    nodeChecks_of_five (s := nodeShift 18) rfl oballGroupP18N2G0 oballGroupP18N2G1 oballGroupP18N2G2
      oballGroupP18N2G3 oballGroupP18N2G4 oballOutputP18N2,
    nodeChecks_of_five (s := nodeShift 18) rfl oballGroupP18N3G0 oballGroupP18N3G1 oballGroupP18N3G2
      oballGroupP18N3G3 oballGroupP18N3G4 oballOutputP18N3,
    nodeChecks_of_five (s := nodeShift 18) rfl oballGroupP18N4G0 oballGroupP18N4G1 oballGroupP18N4G2
      oballGroupP18N4G3 oballGroupP18N4G4 oballOutputP18N4,
    nodeChecks_of_five (s := nodeShift 18) rfl oballGroupP18N5G0 oballGroupP18N5G1 oballGroupP18N5G2
      oballGroupP18N5G3 oballGroupP18N5G4 oballOutputP18N5,
    nodeChecks_of_five (s := nodeShift 18) rfl oballGroupP18N6G0 oballGroupP18N6G1 oballGroupP18N6G2
      oballGroupP18N6G3 oballGroupP18N6G4 oballOutputP18N6,
    nodeChecks_of_five (s := nodeShift 18) rfl oballGroupP18N7G0 oballGroupP18N7G1 oballGroupP18N7G2
      oballGroupP18N7G3 oballGroupP18N7G4 oballOutputP18N7,
    nodeChecks_of_five (s := nodeShift 18) rfl oballGroupP18N8G0 oballGroupP18N8G1 oballGroupP18N8G2
      oballGroupP18N8G3 oballGroupP18N8G4 oballOutputP18N8,
    nodeChecks_of_five (s := nodeShift 18) rfl oballGroupP18N9G0 oballGroupP18N9G1 oballGroupP18N9G2
      oballGroupP18N9G3 oballGroupP18N9G4 oballOutputP18N9,
    nodeChecks_of_five (s := nodeShift 18) rfl oballGroupP18N10G0 oballGroupP18N10G1
      oballGroupP18N10G2 oballGroupP18N10G3 oballGroupP18N10G4 oballOutputP18N10,
    nodeChecks_of_five (s := nodeShift 18) rfl oballGroupP18N11G0 oballGroupP18N11G1
      oballGroupP18N11G2 oballGroupP18N11G3 oballGroupP18N11G4 oballOutputP18N11,
    nodeChecks_of_five (s := nodeShift 18) rfl oballGroupP18N12G0 oballGroupP18N12G1
      oballGroupP18N12G2 oballGroupP18N12G3 oballGroupP18N12G4 oballOutputP18N12,
    nodeChecks_of_five (s := nodeShift 18) rfl oballGroupP18N13G0 oballGroupP18N13G1
      oballGroupP18N13G2 oballGroupP18N13G3 oballGroupP18N13G4 oballOutputP18N13,
    nodeChecks_of_five (s := nodeShift 18) rfl oballGroupP18N14G0 oballGroupP18N14G1
      oballGroupP18N14G2 oballGroupP18N14G3 oballGroupP18N14G4 oballOutputP18N14,
    nodeChecks_of_five (s := nodeShift 18) rfl oballGroupP18N15G0 oballGroupP18N15G1
      oballGroupP18N15G2 oballGroupP18N15G3 oballGroupP18N15G4 oballOutputP18N15,
    nodeChecks_of_five (s := nodeShift 18) rfl oballGroupP18N16G0 oballGroupP18N16G1
      oballGroupP18N16G2 oballGroupP18N16G3 oballGroupP18N16G4 oballOutputP18N16,
    nodeChecks_of_five (s := nodeShift 18) rfl oballGroupP18N17G0 oballGroupP18N17G1
      oballGroupP18N17G2 oballGroupP18N17G3 oballGroupP18N17G4 oballOutputP18N17,
    nodeChecks_of_five (s := nodeShift 18) rfl oballGroupP18N18G0 oballGroupP18N18G1
      oballGroupP18N18G2 oballGroupP18N18G3 oballGroupP18N18G4 oballOutputP18N18,
    nodeChecks_of_five (s := nodeShift 18) rfl oballGroupP18N19G0 oballGroupP18N19G1
      oballGroupP18N19G2 oballGroupP18N19G3 oballGroupP18N19G4 oballOutputP18N19,
    nodeChecks_of_five (s := nodeShift 18) rfl oballGroupP18N20G0 oballGroupP18N20G1
      oballGroupP18N20G2 oballGroupP18N20G3 oballGroupP18N20G4 oballOutputP18N20,
    nodeChecks_of_five (s := nodeShift 18) rfl oballGroupP18N21G0 oballGroupP18N21G1
      oballGroupP18N21G2 oballGroupP18N21G3 oballGroupP18N21G4 oballOutputP18N21,
    nodeChecks_of_five (s := nodeShift 18) rfl oballGroupP18N22G0 oballGroupP18N22G1
      oballGroupP18N22G2 oballGroupP18N22G3 oballGroupP18N22G4 oballOutputP18N22,
    nodeChecks_of_five (s := nodeShift 18) rfl oballGroupP18N23G0 oballGroupP18N23G1
      oballGroupP18N23G2 oballGroupP18N23G3 oballGroupP18N23G4 oballOutputP18N23,
    nodeChecks_of_five (s := nodeShift 18) rfl oballGroupP18N24G0 oballGroupP18N24G1
      oballGroupP18N24G2 oballGroupP18N24G3 oballGroupP18N24G4 oballOutputP18N24,
    nodeChecks_of_five (s := nodeShift 18) rfl oballGroupP18N25G0 oballGroupP18N25G1
      oballGroupP18N25G2 oballGroupP18N25G3 oballGroupP18N25G4 oballOutputP18N25,
    nodeChecks_of_five (s := nodeShift 18) rfl oballGroupP18N26G0 oballGroupP18N26G1
      oballGroupP18N26G2 oballGroupP18N26G3 oballGroupP18N26G4 oballOutputP18N26,
    nodeChecks_of_five (s := nodeShift 18) rfl oballGroupP18N27G0 oballGroupP18N27G1
      oballGroupP18N27G2 oballGroupP18N27G3 oballGroupP18N27G4 oballOutputP18N27,
    nodeChecks_of_five (s := nodeShift 18) rfl oballGroupP18N28G0 oballGroupP18N28G1
      oballGroupP18N28G2 oballGroupP18N28G3 oballGroupP18N28G4 oballOutputP18N28,
    nodeChecks_of_five (s := nodeShift 18) rfl oballGroupP18N29G0 oballGroupP18N29G1
      oballGroupP18N29G2 oballGroupP18N29G3 oballGroupP18N29G4 oballOutputP18N29,
    nodeChecks_of_five (s := nodeShift 18) rfl oballGroupP18N30G0 oballGroupP18N30G1
      oballGroupP18N30G2 oballGroupP18N30G3 oballGroupP18N30G4 oballOutputP18N30,
    nodeChecks_of_five (s := nodeShift 18) rfl oballGroupP18N31G0 oballGroupP18N31G1
      oballGroupP18N31G2 oballGroupP18N31G3 oballGroupP18N31G4 oballOutputP18N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `18`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP18G0 : ℕ := kernel_nat% (panelSumNat 18 0 oballPanelOutP18)

/-- The literal of the block `0` of panel `18` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP18G0 :
    (oballPanelSumP18G0 : ℤ) = panelSumInt 18 0 oballPanelOutP18 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `18`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP18G1 : ℕ := kernel_nat% (panelSumNat 18 1 oballPanelOutP18)

/-- The literal of the block `1` of panel `18` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP18G1 :
    (oballPanelSumP18G1 : ℤ) = panelSumInt 18 1 oballPanelOutP18 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `18`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP18G2 : ℕ := kernel_nat% (panelSumNat 18 2 oballPanelOutP18)

/-- The literal of the block `2` of panel `18` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP18G2 :
    (oballPanelSumP18G2 : ℤ) = panelSumInt 18 2 oballPanelOutP18 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `18`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP18G3 : ℕ := kernel_nat% (panelSumNat 18 3 oballPanelOutP18)

/-- The literal of the block `3` of panel `18` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP18G3 :
    (oballPanelSumP18G3 : ℤ) = panelSumInt 18 3 oballPanelOutP18 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `18`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP18G4 : ℕ := kernel_nat% (panelSumNat 18 4 oballPanelOutP18)

/-- The literal of the block `4` of panel `18` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP18G4 :
    (oballPanelSumP18G4 : ℤ) = panelSumInt 18 4 oballPanelOutP18 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `18`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP18 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP18G0, oballPanelSumP18G1, oballPanelSumP18G2, oballPanelSumP18G3,
    oballPanelSumP18G4] g 0

/-- **The sums of the rule on panel `18`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 18` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP18 : ∀ g < 5, (oballPanelSumsP18 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 18 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 18 g fun i hi ↦ (oballPanelChecksP18 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP18G0, oballPanelSumEqP18G1, oballPanelSumEqP18G2,
    oballPanelSumEqP18G3, oballPanelSumEqP18G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
