/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P37Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P37Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P37Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P37Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P37Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P37Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P37Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P37Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `37`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `37` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP37` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP37` (one example): `NodeChecks 37 i (oballPanelOutP37 i)` for `i < 32`.
* `oballPanelSumP37G<g>`, `oballPanelSumEqP37G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP37`, `oballPanelPairSumP37` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 37` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 37` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP37N<i>G<g>`,
`oballOutputP37N<i>` of the node modules `P37Q0.lean` to `P37Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `37`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP37 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP37N0, oballOutP37N1, oballOutP37N2, oballOutP37N3, oballOutP37N4,
    oballOutP37N5, oballOutP37N6, oballOutP37N7, oballOutP37N8, oballOutP37N9,
    oballOutP37N10, oballOutP37N11, oballOutP37N12, oballOutP37N13, oballOutP37N14,
    oballOutP37N15, oballOutP37N16, oballOutP37N17, oballOutP37N18, oballOutP37N19,
    oballOutP37N20, oballOutP37N21, oballOutP37N22, oballOutP37N23, oballOutP37N24,
    oballOutP37N25, oballOutP37N26, oballOutP37N27, oballOutP37N28, oballOutP37N29,
    oballOutP37N30, oballOutP37N31] i 0

/-- **Every node of panel `37` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP37 : ∀ i < 32, NodeChecks 37 i (oballPanelOutP37 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := 1) rfl oballGroupP37N0G0 oballGroupP37N0G1 oballGroupP37N0G2
      oballGroupP37N0G3 oballGroupP37N0G4 oballOutputP37N0,
    nodeChecks_of_five (s := 1) rfl oballGroupP37N1G0 oballGroupP37N1G1 oballGroupP37N1G2
      oballGroupP37N1G3 oballGroupP37N1G4 oballOutputP37N1,
    nodeChecks_of_five (s := 1) rfl oballGroupP37N2G0 oballGroupP37N2G1 oballGroupP37N2G2
      oballGroupP37N2G3 oballGroupP37N2G4 oballOutputP37N2,
    nodeChecks_of_five (s := 1) rfl oballGroupP37N3G0 oballGroupP37N3G1 oballGroupP37N3G2
      oballGroupP37N3G3 oballGroupP37N3G4 oballOutputP37N3,
    nodeChecks_of_five (s := 1) rfl oballGroupP37N4G0 oballGroupP37N4G1 oballGroupP37N4G2
      oballGroupP37N4G3 oballGroupP37N4G4 oballOutputP37N4,
    nodeChecks_of_five (s := 1) rfl oballGroupP37N5G0 oballGroupP37N5G1 oballGroupP37N5G2
      oballGroupP37N5G3 oballGroupP37N5G4 oballOutputP37N5,
    nodeChecks_of_five (s := 1) rfl oballGroupP37N6G0 oballGroupP37N6G1 oballGroupP37N6G2
      oballGroupP37N6G3 oballGroupP37N6G4 oballOutputP37N6,
    nodeChecks_of_five (s := 1) rfl oballGroupP37N7G0 oballGroupP37N7G1 oballGroupP37N7G2
      oballGroupP37N7G3 oballGroupP37N7G4 oballOutputP37N7,
    nodeChecks_of_five (s := 1) rfl oballGroupP37N8G0 oballGroupP37N8G1 oballGroupP37N8G2
      oballGroupP37N8G3 oballGroupP37N8G4 oballOutputP37N8,
    nodeChecks_of_five (s := 1) rfl oballGroupP37N9G0 oballGroupP37N9G1 oballGroupP37N9G2
      oballGroupP37N9G3 oballGroupP37N9G4 oballOutputP37N9,
    nodeChecks_of_five (s := 1) rfl oballGroupP37N10G0 oballGroupP37N10G1 oballGroupP37N10G2
      oballGroupP37N10G3 oballGroupP37N10G4 oballOutputP37N10,
    nodeChecks_of_five (s := 1) rfl oballGroupP37N11G0 oballGroupP37N11G1 oballGroupP37N11G2
      oballGroupP37N11G3 oballGroupP37N11G4 oballOutputP37N11,
    nodeChecks_of_five (s := 1) rfl oballGroupP37N12G0 oballGroupP37N12G1 oballGroupP37N12G2
      oballGroupP37N12G3 oballGroupP37N12G4 oballOutputP37N12,
    nodeChecks_of_five (s := 1) rfl oballGroupP37N13G0 oballGroupP37N13G1 oballGroupP37N13G2
      oballGroupP37N13G3 oballGroupP37N13G4 oballOutputP37N13,
    nodeChecks_of_five (s := 1) rfl oballGroupP37N14G0 oballGroupP37N14G1 oballGroupP37N14G2
      oballGroupP37N14G3 oballGroupP37N14G4 oballOutputP37N14,
    nodeChecks_of_five (s := 1) rfl oballGroupP37N15G0 oballGroupP37N15G1 oballGroupP37N15G2
      oballGroupP37N15G3 oballGroupP37N15G4 oballOutputP37N15,
    nodeChecks_of_five (s := 1) rfl oballGroupP37N16G0 oballGroupP37N16G1 oballGroupP37N16G2
      oballGroupP37N16G3 oballGroupP37N16G4 oballOutputP37N16,
    nodeChecks_of_five (s := 1) rfl oballGroupP37N17G0 oballGroupP37N17G1 oballGroupP37N17G2
      oballGroupP37N17G3 oballGroupP37N17G4 oballOutputP37N17,
    nodeChecks_of_five (s := 1) rfl oballGroupP37N18G0 oballGroupP37N18G1 oballGroupP37N18G2
      oballGroupP37N18G3 oballGroupP37N18G4 oballOutputP37N18,
    nodeChecks_of_five (s := 1) rfl oballGroupP37N19G0 oballGroupP37N19G1 oballGroupP37N19G2
      oballGroupP37N19G3 oballGroupP37N19G4 oballOutputP37N19,
    nodeChecks_of_five (s := 1) rfl oballGroupP37N20G0 oballGroupP37N20G1 oballGroupP37N20G2
      oballGroupP37N20G3 oballGroupP37N20G4 oballOutputP37N20,
    nodeChecks_of_five (s := 1) rfl oballGroupP37N21G0 oballGroupP37N21G1 oballGroupP37N21G2
      oballGroupP37N21G3 oballGroupP37N21G4 oballOutputP37N21,
    nodeChecks_of_five (s := 1) rfl oballGroupP37N22G0 oballGroupP37N22G1 oballGroupP37N22G2
      oballGroupP37N22G3 oballGroupP37N22G4 oballOutputP37N22,
    nodeChecks_of_five (s := 1) rfl oballGroupP37N23G0 oballGroupP37N23G1 oballGroupP37N23G2
      oballGroupP37N23G3 oballGroupP37N23G4 oballOutputP37N23,
    nodeChecks_of_five (s := 1) rfl oballGroupP37N24G0 oballGroupP37N24G1 oballGroupP37N24G2
      oballGroupP37N24G3 oballGroupP37N24G4 oballOutputP37N24,
    nodeChecks_of_five (s := 1) rfl oballGroupP37N25G0 oballGroupP37N25G1 oballGroupP37N25G2
      oballGroupP37N25G3 oballGroupP37N25G4 oballOutputP37N25,
    nodeChecks_of_five (s := 1) rfl oballGroupP37N26G0 oballGroupP37N26G1 oballGroupP37N26G2
      oballGroupP37N26G3 oballGroupP37N26G4 oballOutputP37N26,
    nodeChecks_of_five (s := 1) rfl oballGroupP37N27G0 oballGroupP37N27G1 oballGroupP37N27G2
      oballGroupP37N27G3 oballGroupP37N27G4 oballOutputP37N27,
    nodeChecks_of_five (s := 1) rfl oballGroupP37N28G0 oballGroupP37N28G1 oballGroupP37N28G2
      oballGroupP37N28G3 oballGroupP37N28G4 oballOutputP37N28,
    nodeChecks_of_five (s := 1) rfl oballGroupP37N29G0 oballGroupP37N29G1 oballGroupP37N29G2
      oballGroupP37N29G3 oballGroupP37N29G4 oballOutputP37N29,
    nodeChecks_of_five (s := 1) rfl oballGroupP37N30G0 oballGroupP37N30G1 oballGroupP37N30G2
      oballGroupP37N30G3 oballGroupP37N30G4 oballOutputP37N30,
    nodeChecks_of_five (s := 1) rfl oballGroupP37N31G0 oballGroupP37N31G1 oballGroupP37N31G2
      oballGroupP37N31G3 oballGroupP37N31G4 oballOutputP37N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `37`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP37G0 : ℕ := kernel_nat% (panelSumNat 37 0 oballPanelOutP37)

/-- The literal of the block `0` of panel `37` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP37G0 :
    (oballPanelSumP37G0 : ℤ) = panelSumInt 37 0 oballPanelOutP37 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `37`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP37G1 : ℕ := kernel_nat% (panelSumNat 37 1 oballPanelOutP37)

/-- The literal of the block `1` of panel `37` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP37G1 :
    (oballPanelSumP37G1 : ℤ) = panelSumInt 37 1 oballPanelOutP37 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `37`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP37G2 : ℕ := kernel_nat% (panelSumNat 37 2 oballPanelOutP37)

/-- The literal of the block `2` of panel `37` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP37G2 :
    (oballPanelSumP37G2 : ℤ) = panelSumInt 37 2 oballPanelOutP37 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `37`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP37G3 : ℕ := kernel_nat% (panelSumNat 37 3 oballPanelOutP37)

/-- The literal of the block `3` of panel `37` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP37G3 :
    (oballPanelSumP37G3 : ℤ) = panelSumInt 37 3 oballPanelOutP37 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `37`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP37G4 : ℕ := kernel_nat% (panelSumNat 37 4 oballPanelOutP37)

/-- The literal of the block `4` of panel `37` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP37G4 :
    (oballPanelSumP37G4 : ℤ) = panelSumInt 37 4 oballPanelOutP37 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `37`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP37 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP37G0, oballPanelSumP37G1, oballPanelSumP37G2, oballPanelSumP37G3,
    oballPanelSumP37G4] g 0

/-- **The sums of the rule on panel `37`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 37` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP37 : ∀ g < 5, (oballPanelSumsP37 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 37 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 37 g fun i hi ↦ (oballPanelChecksP37 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP37G0, oballPanelSumEqP37G1, oballPanelSumEqP37G2,
    oballPanelSumEqP37G3, oballPanelSumEqP37G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
