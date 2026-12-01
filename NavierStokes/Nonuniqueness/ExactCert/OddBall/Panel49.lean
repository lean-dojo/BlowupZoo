/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P49Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P49Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P49Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P49Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P49Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P49Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P49Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P49Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `49`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `49` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP49` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP49` (one example): `NodeChecks 49 i (oballPanelOutP49 i)` for `i < 32`.
* `oballPanelSumP49G<g>`, `oballPanelSumEqP49G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP49`, `oballPanelPairSumP49` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 49` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 49` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP49N<i>G<g>`,
`oballOutputP49N<i>` of the node modules `P49Q0.lean` to `P49Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `49`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP49 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP49N0, oballOutP49N1, oballOutP49N2, oballOutP49N3, oballOutP49N4,
    oballOutP49N5, oballOutP49N6, oballOutP49N7, oballOutP49N8, oballOutP49N9,
    oballOutP49N10, oballOutP49N11, oballOutP49N12, oballOutP49N13, oballOutP49N14,
    oballOutP49N15, oballOutP49N16, oballOutP49N17, oballOutP49N18, oballOutP49N19,
    oballOutP49N20, oballOutP49N21, oballOutP49N22, oballOutP49N23, oballOutP49N24,
    oballOutP49N25, oballOutP49N26, oballOutP49N27, oballOutP49N28, oballOutP49N29,
    oballOutP49N30, oballOutP49N31] i 0

/-- **Every node of panel `49` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP49 : ∀ i < 32, NodeChecks 49 i (oballPanelOutP49 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 49) rfl oballGroupP49N0G0 oballGroupP49N0G1 oballGroupP49N0G2
      oballGroupP49N0G3 oballGroupP49N0G4 oballOutputP49N0,
    nodeChecks_of_five (s := nodeShift 49) rfl oballGroupP49N1G0 oballGroupP49N1G1 oballGroupP49N1G2
      oballGroupP49N1G3 oballGroupP49N1G4 oballOutputP49N1,
    nodeChecks_of_five (s := nodeShift 49) rfl oballGroupP49N2G0 oballGroupP49N2G1 oballGroupP49N2G2
      oballGroupP49N2G3 oballGroupP49N2G4 oballOutputP49N2,
    nodeChecks_of_five (s := nodeShift 49) rfl oballGroupP49N3G0 oballGroupP49N3G1 oballGroupP49N3G2
      oballGroupP49N3G3 oballGroupP49N3G4 oballOutputP49N3,
    nodeChecks_of_five (s := nodeShift 49) rfl oballGroupP49N4G0 oballGroupP49N4G1 oballGroupP49N4G2
      oballGroupP49N4G3 oballGroupP49N4G4 oballOutputP49N4,
    nodeChecks_of_five (s := nodeShift 49) rfl oballGroupP49N5G0 oballGroupP49N5G1 oballGroupP49N5G2
      oballGroupP49N5G3 oballGroupP49N5G4 oballOutputP49N5,
    nodeChecks_of_five (s := nodeShift 49) rfl oballGroupP49N6G0 oballGroupP49N6G1 oballGroupP49N6G2
      oballGroupP49N6G3 oballGroupP49N6G4 oballOutputP49N6,
    nodeChecks_of_five (s := nodeShift 49) rfl oballGroupP49N7G0 oballGroupP49N7G1 oballGroupP49N7G2
      oballGroupP49N7G3 oballGroupP49N7G4 oballOutputP49N7,
    nodeChecks_of_five (s := nodeShift 49) rfl oballGroupP49N8G0 oballGroupP49N8G1 oballGroupP49N8G2
      oballGroupP49N8G3 oballGroupP49N8G4 oballOutputP49N8,
    nodeChecks_of_five (s := nodeShift 49) rfl oballGroupP49N9G0 oballGroupP49N9G1 oballGroupP49N9G2
      oballGroupP49N9G3 oballGroupP49N9G4 oballOutputP49N9,
    nodeChecks_of_five (s := nodeShift 49) rfl oballGroupP49N10G0 oballGroupP49N10G1
      oballGroupP49N10G2 oballGroupP49N10G3 oballGroupP49N10G4 oballOutputP49N10,
    nodeChecks_of_five (s := nodeShift 49) rfl oballGroupP49N11G0 oballGroupP49N11G1
      oballGroupP49N11G2 oballGroupP49N11G3 oballGroupP49N11G4 oballOutputP49N11,
    nodeChecks_of_five (s := nodeShift 49) rfl oballGroupP49N12G0 oballGroupP49N12G1
      oballGroupP49N12G2 oballGroupP49N12G3 oballGroupP49N12G4 oballOutputP49N12,
    nodeChecks_of_five (s := nodeShift 49) rfl oballGroupP49N13G0 oballGroupP49N13G1
      oballGroupP49N13G2 oballGroupP49N13G3 oballGroupP49N13G4 oballOutputP49N13,
    nodeChecks_of_five (s := nodeShift 49) rfl oballGroupP49N14G0 oballGroupP49N14G1
      oballGroupP49N14G2 oballGroupP49N14G3 oballGroupP49N14G4 oballOutputP49N14,
    nodeChecks_of_five (s := nodeShift 49) rfl oballGroupP49N15G0 oballGroupP49N15G1
      oballGroupP49N15G2 oballGroupP49N15G3 oballGroupP49N15G4 oballOutputP49N15,
    nodeChecks_of_five (s := nodeShift 49) rfl oballGroupP49N16G0 oballGroupP49N16G1
      oballGroupP49N16G2 oballGroupP49N16G3 oballGroupP49N16G4 oballOutputP49N16,
    nodeChecks_of_five (s := nodeShift 49) rfl oballGroupP49N17G0 oballGroupP49N17G1
      oballGroupP49N17G2 oballGroupP49N17G3 oballGroupP49N17G4 oballOutputP49N17,
    nodeChecks_of_five (s := nodeShift 49) rfl oballGroupP49N18G0 oballGroupP49N18G1
      oballGroupP49N18G2 oballGroupP49N18G3 oballGroupP49N18G4 oballOutputP49N18,
    nodeChecks_of_five (s := nodeShift 49) rfl oballGroupP49N19G0 oballGroupP49N19G1
      oballGroupP49N19G2 oballGroupP49N19G3 oballGroupP49N19G4 oballOutputP49N19,
    nodeChecks_of_five (s := nodeShift 49) rfl oballGroupP49N20G0 oballGroupP49N20G1
      oballGroupP49N20G2 oballGroupP49N20G3 oballGroupP49N20G4 oballOutputP49N20,
    nodeChecks_of_five (s := nodeShift 49) rfl oballGroupP49N21G0 oballGroupP49N21G1
      oballGroupP49N21G2 oballGroupP49N21G3 oballGroupP49N21G4 oballOutputP49N21,
    nodeChecks_of_five (s := nodeShift 49) rfl oballGroupP49N22G0 oballGroupP49N22G1
      oballGroupP49N22G2 oballGroupP49N22G3 oballGroupP49N22G4 oballOutputP49N22,
    nodeChecks_of_five (s := nodeShift 49) rfl oballGroupP49N23G0 oballGroupP49N23G1
      oballGroupP49N23G2 oballGroupP49N23G3 oballGroupP49N23G4 oballOutputP49N23,
    nodeChecks_of_five (s := nodeShift 49) rfl oballGroupP49N24G0 oballGroupP49N24G1
      oballGroupP49N24G2 oballGroupP49N24G3 oballGroupP49N24G4 oballOutputP49N24,
    nodeChecks_of_five (s := nodeShift 49) rfl oballGroupP49N25G0 oballGroupP49N25G1
      oballGroupP49N25G2 oballGroupP49N25G3 oballGroupP49N25G4 oballOutputP49N25,
    nodeChecks_of_five (s := nodeShift 49) rfl oballGroupP49N26G0 oballGroupP49N26G1
      oballGroupP49N26G2 oballGroupP49N26G3 oballGroupP49N26G4 oballOutputP49N26,
    nodeChecks_of_five (s := nodeShift 49) rfl oballGroupP49N27G0 oballGroupP49N27G1
      oballGroupP49N27G2 oballGroupP49N27G3 oballGroupP49N27G4 oballOutputP49N27,
    nodeChecks_of_five (s := nodeShift 49) rfl oballGroupP49N28G0 oballGroupP49N28G1
      oballGroupP49N28G2 oballGroupP49N28G3 oballGroupP49N28G4 oballOutputP49N28,
    nodeChecks_of_five (s := nodeShift 49) rfl oballGroupP49N29G0 oballGroupP49N29G1
      oballGroupP49N29G2 oballGroupP49N29G3 oballGroupP49N29G4 oballOutputP49N29,
    nodeChecks_of_five (s := nodeShift 49) rfl oballGroupP49N30G0 oballGroupP49N30G1
      oballGroupP49N30G2 oballGroupP49N30G3 oballGroupP49N30G4 oballOutputP49N30,
    nodeChecks_of_five (s := nodeShift 49) rfl oballGroupP49N31G0 oballGroupP49N31G1
      oballGroupP49N31G2 oballGroupP49N31G3 oballGroupP49N31G4 oballOutputP49N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `49`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP49G0 : ℕ := kernel_nat% (panelSumNat 49 0 oballPanelOutP49)

/-- The literal of the block `0` of panel `49` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP49G0 :
    (oballPanelSumP49G0 : ℤ) = panelSumInt 49 0 oballPanelOutP49 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `49`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP49G1 : ℕ := kernel_nat% (panelSumNat 49 1 oballPanelOutP49)

/-- The literal of the block `1` of panel `49` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP49G1 :
    (oballPanelSumP49G1 : ℤ) = panelSumInt 49 1 oballPanelOutP49 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `49`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP49G2 : ℕ := kernel_nat% (panelSumNat 49 2 oballPanelOutP49)

/-- The literal of the block `2` of panel `49` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP49G2 :
    (oballPanelSumP49G2 : ℤ) = panelSumInt 49 2 oballPanelOutP49 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `49`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP49G3 : ℕ := kernel_nat% (panelSumNat 49 3 oballPanelOutP49)

/-- The literal of the block `3` of panel `49` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP49G3 :
    (oballPanelSumP49G3 : ℤ) = panelSumInt 49 3 oballPanelOutP49 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `49`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP49G4 : ℕ := kernel_nat% (panelSumNat 49 4 oballPanelOutP49)

/-- The literal of the block `4` of panel `49` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP49G4 :
    (oballPanelSumP49G4 : ℤ) = panelSumInt 49 4 oballPanelOutP49 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `49`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP49 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP49G0, oballPanelSumP49G1, oballPanelSumP49G2, oballPanelSumP49G3,
    oballPanelSumP49G4] g 0

/-- **The sums of the rule on panel `49`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 49` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP49 : ∀ g < 5, (oballPanelSumsP49 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 49 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 49 g fun i hi ↦ (oballPanelChecksP49 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP49G0, oballPanelSumEqP49G1, oballPanelSumEqP49G2,
    oballPanelSumEqP49G3, oballPanelSumEqP49G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
