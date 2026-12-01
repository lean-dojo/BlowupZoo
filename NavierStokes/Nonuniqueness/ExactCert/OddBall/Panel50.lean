/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P50Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P50Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P50Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P50Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P50Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P50Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P50Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P50Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `50`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `50` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP50` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP50` (one example): `NodeChecks 50 i (oballPanelOutP50 i)` for `i < 32`.
* `oballPanelSumP50G<g>`, `oballPanelSumEqP50G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP50`, `oballPanelPairSumP50` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 50` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 50` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP50N<i>G<g>`,
`oballOutputP50N<i>` of the node modules `P50Q0.lean` to `P50Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `50`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP50 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP50N0, oballOutP50N1, oballOutP50N2, oballOutP50N3, oballOutP50N4,
    oballOutP50N5, oballOutP50N6, oballOutP50N7, oballOutP50N8, oballOutP50N9,
    oballOutP50N10, oballOutP50N11, oballOutP50N12, oballOutP50N13, oballOutP50N14,
    oballOutP50N15, oballOutP50N16, oballOutP50N17, oballOutP50N18, oballOutP50N19,
    oballOutP50N20, oballOutP50N21, oballOutP50N22, oballOutP50N23, oballOutP50N24,
    oballOutP50N25, oballOutP50N26, oballOutP50N27, oballOutP50N28, oballOutP50N29,
    oballOutP50N30, oballOutP50N31] i 0

/-- **Every node of panel `50` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP50 : ∀ i < 32, NodeChecks 50 i (oballPanelOutP50 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 50) rfl oballGroupP50N0G0 oballGroupP50N0G1 oballGroupP50N0G2
      oballGroupP50N0G3 oballGroupP50N0G4 oballOutputP50N0,
    nodeChecks_of_five (s := nodeShift 50) rfl oballGroupP50N1G0 oballGroupP50N1G1 oballGroupP50N1G2
      oballGroupP50N1G3 oballGroupP50N1G4 oballOutputP50N1,
    nodeChecks_of_five (s := nodeShift 50) rfl oballGroupP50N2G0 oballGroupP50N2G1 oballGroupP50N2G2
      oballGroupP50N2G3 oballGroupP50N2G4 oballOutputP50N2,
    nodeChecks_of_five (s := nodeShift 50) rfl oballGroupP50N3G0 oballGroupP50N3G1 oballGroupP50N3G2
      oballGroupP50N3G3 oballGroupP50N3G4 oballOutputP50N3,
    nodeChecks_of_five (s := nodeShift 50) rfl oballGroupP50N4G0 oballGroupP50N4G1 oballGroupP50N4G2
      oballGroupP50N4G3 oballGroupP50N4G4 oballOutputP50N4,
    nodeChecks_of_five (s := nodeShift 50) rfl oballGroupP50N5G0 oballGroupP50N5G1 oballGroupP50N5G2
      oballGroupP50N5G3 oballGroupP50N5G4 oballOutputP50N5,
    nodeChecks_of_five (s := nodeShift 50) rfl oballGroupP50N6G0 oballGroupP50N6G1 oballGroupP50N6G2
      oballGroupP50N6G3 oballGroupP50N6G4 oballOutputP50N6,
    nodeChecks_of_five (s := nodeShift 50) rfl oballGroupP50N7G0 oballGroupP50N7G1 oballGroupP50N7G2
      oballGroupP50N7G3 oballGroupP50N7G4 oballOutputP50N7,
    nodeChecks_of_five (s := nodeShift 50) rfl oballGroupP50N8G0 oballGroupP50N8G1 oballGroupP50N8G2
      oballGroupP50N8G3 oballGroupP50N8G4 oballOutputP50N8,
    nodeChecks_of_five (s := nodeShift 50) rfl oballGroupP50N9G0 oballGroupP50N9G1 oballGroupP50N9G2
      oballGroupP50N9G3 oballGroupP50N9G4 oballOutputP50N9,
    nodeChecks_of_five (s := nodeShift 50) rfl oballGroupP50N10G0 oballGroupP50N10G1
      oballGroupP50N10G2 oballGroupP50N10G3 oballGroupP50N10G4 oballOutputP50N10,
    nodeChecks_of_five (s := nodeShift 50) rfl oballGroupP50N11G0 oballGroupP50N11G1
      oballGroupP50N11G2 oballGroupP50N11G3 oballGroupP50N11G4 oballOutputP50N11,
    nodeChecks_of_five (s := nodeShift 50) rfl oballGroupP50N12G0 oballGroupP50N12G1
      oballGroupP50N12G2 oballGroupP50N12G3 oballGroupP50N12G4 oballOutputP50N12,
    nodeChecks_of_five (s := nodeShift 50) rfl oballGroupP50N13G0 oballGroupP50N13G1
      oballGroupP50N13G2 oballGroupP50N13G3 oballGroupP50N13G4 oballOutputP50N13,
    nodeChecks_of_five (s := nodeShift 50) rfl oballGroupP50N14G0 oballGroupP50N14G1
      oballGroupP50N14G2 oballGroupP50N14G3 oballGroupP50N14G4 oballOutputP50N14,
    nodeChecks_of_five (s := nodeShift 50) rfl oballGroupP50N15G0 oballGroupP50N15G1
      oballGroupP50N15G2 oballGroupP50N15G3 oballGroupP50N15G4 oballOutputP50N15,
    nodeChecks_of_five (s := nodeShift 50) rfl oballGroupP50N16G0 oballGroupP50N16G1
      oballGroupP50N16G2 oballGroupP50N16G3 oballGroupP50N16G4 oballOutputP50N16,
    nodeChecks_of_five (s := nodeShift 50) rfl oballGroupP50N17G0 oballGroupP50N17G1
      oballGroupP50N17G2 oballGroupP50N17G3 oballGroupP50N17G4 oballOutputP50N17,
    nodeChecks_of_five (s := nodeShift 50) rfl oballGroupP50N18G0 oballGroupP50N18G1
      oballGroupP50N18G2 oballGroupP50N18G3 oballGroupP50N18G4 oballOutputP50N18,
    nodeChecks_of_five (s := nodeShift 50) rfl oballGroupP50N19G0 oballGroupP50N19G1
      oballGroupP50N19G2 oballGroupP50N19G3 oballGroupP50N19G4 oballOutputP50N19,
    nodeChecks_of_five (s := nodeShift 50) rfl oballGroupP50N20G0 oballGroupP50N20G1
      oballGroupP50N20G2 oballGroupP50N20G3 oballGroupP50N20G4 oballOutputP50N20,
    nodeChecks_of_five (s := nodeShift 50) rfl oballGroupP50N21G0 oballGroupP50N21G1
      oballGroupP50N21G2 oballGroupP50N21G3 oballGroupP50N21G4 oballOutputP50N21,
    nodeChecks_of_five (s := nodeShift 50) rfl oballGroupP50N22G0 oballGroupP50N22G1
      oballGroupP50N22G2 oballGroupP50N22G3 oballGroupP50N22G4 oballOutputP50N22,
    nodeChecks_of_five (s := nodeShift 50) rfl oballGroupP50N23G0 oballGroupP50N23G1
      oballGroupP50N23G2 oballGroupP50N23G3 oballGroupP50N23G4 oballOutputP50N23,
    nodeChecks_of_five (s := nodeShift 50) rfl oballGroupP50N24G0 oballGroupP50N24G1
      oballGroupP50N24G2 oballGroupP50N24G3 oballGroupP50N24G4 oballOutputP50N24,
    nodeChecks_of_five (s := nodeShift 50) rfl oballGroupP50N25G0 oballGroupP50N25G1
      oballGroupP50N25G2 oballGroupP50N25G3 oballGroupP50N25G4 oballOutputP50N25,
    nodeChecks_of_five (s := nodeShift 50) rfl oballGroupP50N26G0 oballGroupP50N26G1
      oballGroupP50N26G2 oballGroupP50N26G3 oballGroupP50N26G4 oballOutputP50N26,
    nodeChecks_of_five (s := nodeShift 50) rfl oballGroupP50N27G0 oballGroupP50N27G1
      oballGroupP50N27G2 oballGroupP50N27G3 oballGroupP50N27G4 oballOutputP50N27,
    nodeChecks_of_five (s := nodeShift 50) rfl oballGroupP50N28G0 oballGroupP50N28G1
      oballGroupP50N28G2 oballGroupP50N28G3 oballGroupP50N28G4 oballOutputP50N28,
    nodeChecks_of_five (s := nodeShift 50) rfl oballGroupP50N29G0 oballGroupP50N29G1
      oballGroupP50N29G2 oballGroupP50N29G3 oballGroupP50N29G4 oballOutputP50N29,
    nodeChecks_of_five (s := nodeShift 50) rfl oballGroupP50N30G0 oballGroupP50N30G1
      oballGroupP50N30G2 oballGroupP50N30G3 oballGroupP50N30G4 oballOutputP50N30,
    nodeChecks_of_five (s := nodeShift 50) rfl oballGroupP50N31G0 oballGroupP50N31G1
      oballGroupP50N31G2 oballGroupP50N31G3 oballGroupP50N31G4 oballOutputP50N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `50`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP50G0 : ℕ := kernel_nat% (panelSumNat 50 0 oballPanelOutP50)

/-- The literal of the block `0` of panel `50` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP50G0 :
    (oballPanelSumP50G0 : ℤ) = panelSumInt 50 0 oballPanelOutP50 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `50`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP50G1 : ℕ := kernel_nat% (panelSumNat 50 1 oballPanelOutP50)

/-- The literal of the block `1` of panel `50` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP50G1 :
    (oballPanelSumP50G1 : ℤ) = panelSumInt 50 1 oballPanelOutP50 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `50`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP50G2 : ℕ := kernel_nat% (panelSumNat 50 2 oballPanelOutP50)

/-- The literal of the block `2` of panel `50` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP50G2 :
    (oballPanelSumP50G2 : ℤ) = panelSumInt 50 2 oballPanelOutP50 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `50`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP50G3 : ℕ := kernel_nat% (panelSumNat 50 3 oballPanelOutP50)

/-- The literal of the block `3` of panel `50` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP50G3 :
    (oballPanelSumP50G3 : ℤ) = panelSumInt 50 3 oballPanelOutP50 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `50`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP50G4 : ℕ := kernel_nat% (panelSumNat 50 4 oballPanelOutP50)

/-- The literal of the block `4` of panel `50` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP50G4 :
    (oballPanelSumP50G4 : ℤ) = panelSumInt 50 4 oballPanelOutP50 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `50`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP50 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP50G0, oballPanelSumP50G1, oballPanelSumP50G2, oballPanelSumP50G3,
    oballPanelSumP50G4] g 0

/-- **The sums of the rule on panel `50`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 50` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP50 : ∀ g < 5, (oballPanelSumsP50 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 50 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 50 g fun i hi ↦ (oballPanelChecksP50 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP50G0, oballPanelSumEqP50G1, oballPanelSumEqP50G2,
    oballPanelSumEqP50G3, oballPanelSumEqP50G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
