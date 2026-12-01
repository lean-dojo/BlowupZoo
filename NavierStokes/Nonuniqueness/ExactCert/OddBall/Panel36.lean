/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P36Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P36Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P36Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P36Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P36Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P36Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P36Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P36Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `36`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `36` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP36` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP36` (one example): `NodeChecks 36 i (oballPanelOutP36 i)` for `i < 32`.
* `oballPanelSumP36G<g>`, `oballPanelSumEqP36G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP36`, `oballPanelPairSumP36` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 36` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 36` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP36N<i>G<g>`,
`oballOutputP36N<i>` of the node modules `P36Q0.lean` to `P36Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `36`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP36 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP36N0, oballOutP36N1, oballOutP36N2, oballOutP36N3, oballOutP36N4,
    oballOutP36N5, oballOutP36N6, oballOutP36N7, oballOutP36N8, oballOutP36N9,
    oballOutP36N10, oballOutP36N11, oballOutP36N12, oballOutP36N13, oballOutP36N14,
    oballOutP36N15, oballOutP36N16, oballOutP36N17, oballOutP36N18, oballOutP36N19,
    oballOutP36N20, oballOutP36N21, oballOutP36N22, oballOutP36N23, oballOutP36N24,
    oballOutP36N25, oballOutP36N26, oballOutP36N27, oballOutP36N28, oballOutP36N29,
    oballOutP36N30, oballOutP36N31] i 0

/-- **Every node of panel `36` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP36 : ∀ i < 32, NodeChecks 36 i (oballPanelOutP36 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := 1) rfl oballGroupP36N0G0 oballGroupP36N0G1 oballGroupP36N0G2
      oballGroupP36N0G3 oballGroupP36N0G4 oballOutputP36N0,
    nodeChecks_of_five (s := 1) rfl oballGroupP36N1G0 oballGroupP36N1G1 oballGroupP36N1G2
      oballGroupP36N1G3 oballGroupP36N1G4 oballOutputP36N1,
    nodeChecks_of_five (s := 1) rfl oballGroupP36N2G0 oballGroupP36N2G1 oballGroupP36N2G2
      oballGroupP36N2G3 oballGroupP36N2G4 oballOutputP36N2,
    nodeChecks_of_five (s := 1) rfl oballGroupP36N3G0 oballGroupP36N3G1 oballGroupP36N3G2
      oballGroupP36N3G3 oballGroupP36N3G4 oballOutputP36N3,
    nodeChecks_of_five (s := 1) rfl oballGroupP36N4G0 oballGroupP36N4G1 oballGroupP36N4G2
      oballGroupP36N4G3 oballGroupP36N4G4 oballOutputP36N4,
    nodeChecks_of_five (s := 1) rfl oballGroupP36N5G0 oballGroupP36N5G1 oballGroupP36N5G2
      oballGroupP36N5G3 oballGroupP36N5G4 oballOutputP36N5,
    nodeChecks_of_five (s := 1) rfl oballGroupP36N6G0 oballGroupP36N6G1 oballGroupP36N6G2
      oballGroupP36N6G3 oballGroupP36N6G4 oballOutputP36N6,
    nodeChecks_of_five (s := 1) rfl oballGroupP36N7G0 oballGroupP36N7G1 oballGroupP36N7G2
      oballGroupP36N7G3 oballGroupP36N7G4 oballOutputP36N7,
    nodeChecks_of_five (s := 1) rfl oballGroupP36N8G0 oballGroupP36N8G1 oballGroupP36N8G2
      oballGroupP36N8G3 oballGroupP36N8G4 oballOutputP36N8,
    nodeChecks_of_five (s := 1) rfl oballGroupP36N9G0 oballGroupP36N9G1 oballGroupP36N9G2
      oballGroupP36N9G3 oballGroupP36N9G4 oballOutputP36N9,
    nodeChecks_of_five (s := 1) rfl oballGroupP36N10G0 oballGroupP36N10G1 oballGroupP36N10G2
      oballGroupP36N10G3 oballGroupP36N10G4 oballOutputP36N10,
    nodeChecks_of_five (s := 1) rfl oballGroupP36N11G0 oballGroupP36N11G1 oballGroupP36N11G2
      oballGroupP36N11G3 oballGroupP36N11G4 oballOutputP36N11,
    nodeChecks_of_five (s := 1) rfl oballGroupP36N12G0 oballGroupP36N12G1 oballGroupP36N12G2
      oballGroupP36N12G3 oballGroupP36N12G4 oballOutputP36N12,
    nodeChecks_of_five (s := 1) rfl oballGroupP36N13G0 oballGroupP36N13G1 oballGroupP36N13G2
      oballGroupP36N13G3 oballGroupP36N13G4 oballOutputP36N13,
    nodeChecks_of_five (s := 1) rfl oballGroupP36N14G0 oballGroupP36N14G1 oballGroupP36N14G2
      oballGroupP36N14G3 oballGroupP36N14G4 oballOutputP36N14,
    nodeChecks_of_five (s := 1) rfl oballGroupP36N15G0 oballGroupP36N15G1 oballGroupP36N15G2
      oballGroupP36N15G3 oballGroupP36N15G4 oballOutputP36N15,
    nodeChecks_of_five (s := 1) rfl oballGroupP36N16G0 oballGroupP36N16G1 oballGroupP36N16G2
      oballGroupP36N16G3 oballGroupP36N16G4 oballOutputP36N16,
    nodeChecks_of_five (s := 1) rfl oballGroupP36N17G0 oballGroupP36N17G1 oballGroupP36N17G2
      oballGroupP36N17G3 oballGroupP36N17G4 oballOutputP36N17,
    nodeChecks_of_five (s := 1) rfl oballGroupP36N18G0 oballGroupP36N18G1 oballGroupP36N18G2
      oballGroupP36N18G3 oballGroupP36N18G4 oballOutputP36N18,
    nodeChecks_of_five (s := 1) rfl oballGroupP36N19G0 oballGroupP36N19G1 oballGroupP36N19G2
      oballGroupP36N19G3 oballGroupP36N19G4 oballOutputP36N19,
    nodeChecks_of_five (s := 1) rfl oballGroupP36N20G0 oballGroupP36N20G1 oballGroupP36N20G2
      oballGroupP36N20G3 oballGroupP36N20G4 oballOutputP36N20,
    nodeChecks_of_five (s := 1) rfl oballGroupP36N21G0 oballGroupP36N21G1 oballGroupP36N21G2
      oballGroupP36N21G3 oballGroupP36N21G4 oballOutputP36N21,
    nodeChecks_of_five (s := 1) rfl oballGroupP36N22G0 oballGroupP36N22G1 oballGroupP36N22G2
      oballGroupP36N22G3 oballGroupP36N22G4 oballOutputP36N22,
    nodeChecks_of_five (s := 1) rfl oballGroupP36N23G0 oballGroupP36N23G1 oballGroupP36N23G2
      oballGroupP36N23G3 oballGroupP36N23G4 oballOutputP36N23,
    nodeChecks_of_five (s := 1) rfl oballGroupP36N24G0 oballGroupP36N24G1 oballGroupP36N24G2
      oballGroupP36N24G3 oballGroupP36N24G4 oballOutputP36N24,
    nodeChecks_of_five (s := 1) rfl oballGroupP36N25G0 oballGroupP36N25G1 oballGroupP36N25G2
      oballGroupP36N25G3 oballGroupP36N25G4 oballOutputP36N25,
    nodeChecks_of_five (s := 1) rfl oballGroupP36N26G0 oballGroupP36N26G1 oballGroupP36N26G2
      oballGroupP36N26G3 oballGroupP36N26G4 oballOutputP36N26,
    nodeChecks_of_five (s := 1) rfl oballGroupP36N27G0 oballGroupP36N27G1 oballGroupP36N27G2
      oballGroupP36N27G3 oballGroupP36N27G4 oballOutputP36N27,
    nodeChecks_of_five (s := 1) rfl oballGroupP36N28G0 oballGroupP36N28G1 oballGroupP36N28G2
      oballGroupP36N28G3 oballGroupP36N28G4 oballOutputP36N28,
    nodeChecks_of_five (s := 1) rfl oballGroupP36N29G0 oballGroupP36N29G1 oballGroupP36N29G2
      oballGroupP36N29G3 oballGroupP36N29G4 oballOutputP36N29,
    nodeChecks_of_five (s := 1) rfl oballGroupP36N30G0 oballGroupP36N30G1 oballGroupP36N30G2
      oballGroupP36N30G3 oballGroupP36N30G4 oballOutputP36N30,
    nodeChecks_of_five (s := 1) rfl oballGroupP36N31G0 oballGroupP36N31G1 oballGroupP36N31G2
      oballGroupP36N31G3 oballGroupP36N31G4 oballOutputP36N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `36`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP36G0 : ℕ := kernel_nat% (panelSumNat 36 0 oballPanelOutP36)

/-- The literal of the block `0` of panel `36` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP36G0 :
    (oballPanelSumP36G0 : ℤ) = panelSumInt 36 0 oballPanelOutP36 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `36`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP36G1 : ℕ := kernel_nat% (panelSumNat 36 1 oballPanelOutP36)

/-- The literal of the block `1` of panel `36` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP36G1 :
    (oballPanelSumP36G1 : ℤ) = panelSumInt 36 1 oballPanelOutP36 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `36`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP36G2 : ℕ := kernel_nat% (panelSumNat 36 2 oballPanelOutP36)

/-- The literal of the block `2` of panel `36` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP36G2 :
    (oballPanelSumP36G2 : ℤ) = panelSumInt 36 2 oballPanelOutP36 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `36`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP36G3 : ℕ := kernel_nat% (panelSumNat 36 3 oballPanelOutP36)

/-- The literal of the block `3` of panel `36` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP36G3 :
    (oballPanelSumP36G3 : ℤ) = panelSumInt 36 3 oballPanelOutP36 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `36`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP36G4 : ℕ := kernel_nat% (panelSumNat 36 4 oballPanelOutP36)

/-- The literal of the block `4` of panel `36` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP36G4 :
    (oballPanelSumP36G4 : ℤ) = panelSumInt 36 4 oballPanelOutP36 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `36`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP36 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP36G0, oballPanelSumP36G1, oballPanelSumP36G2, oballPanelSumP36G3,
    oballPanelSumP36G4] g 0

/-- **The sums of the rule on panel `36`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 36` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP36 : ∀ g < 5, (oballPanelSumsP36 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 36 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 36 g fun i hi ↦ (oballPanelChecksP36 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP36G0, oballPanelSumEqP36G1, oballPanelSumEqP36G2,
    oballPanelSumEqP36G3, oballPanelSumEqP36G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
