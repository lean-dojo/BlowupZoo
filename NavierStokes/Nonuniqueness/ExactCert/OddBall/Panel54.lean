/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P54Q0
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P54Q1
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P54Q2
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P54Q3
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P54Q4
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P54Q5
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P54Q6
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.P54Q7
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import Upstream.SymLean.Numerics.KernelLiteral
public import CAS.Numerics.Tactic

/-!
# The ball family of the odd residual columns on panel `54`

## Motivation

The rule behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43) sums the outputs of the node kernel over the `2048` nodes of `64` panels of the radius.
Did every node of panel `54` pass its six checks, and what are the weighted sums of the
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

* `oballPanelOutP54` (one example): the stored outputs of the nodes of the panel.
* `oballPanelChecksP54` (one example): `NodeChecks 54 i (oballPanelOutP54 i)` for `i < 32`.
* `oballPanelSumP54G<g>`, `oballPanelSumEqP54G<g>`, `g < 5` (one example each): the literal
  of the weighted sum of the pair rows of the block `g`, and its kernel check.
* `oballPanelSumsP54`, `oballPanelPairSumP54` (one example): for `g < 5` the stored sum of the
  block `g` is `panelPairSum panelScale 64 930 (ballBlockOut g) 54` plus `zBias 256 930`.

## Relations

`NodeChecks`, `nodeChecks_of_five` (`NodeFacts.lean`), with the scale of the node modules of
the panel, which is `familyShift 54` (`FamilyShift.lean`); `panelSumNat`, `panelSumInt`,
`panelSumInt_eq` (`PanelSums.lean`); `BallRule.panelPairSum`
(`Exact/BallRule/PanelRulePrograms.lean`); the theorems `oballGroupP54N<i>G<g>`,
`oballOutputP54N<i>` of the node modules `P54Q0.lean` to `P54Q7.lean`; SymLean's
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

/-- The stored outputs of the five blocks at the node `i` of panel `54`, and `0` for
`i ≥ 32`. -/
noncomputable def oballPanelOutP54 (i : ℕ) : ℕ :=
  List.getD [
    oballOutP54N0, oballOutP54N1, oballOutP54N2, oballOutP54N3, oballOutP54N4,
    oballOutP54N5, oballOutP54N6, oballOutP54N7, oballOutP54N8, oballOutP54N9,
    oballOutP54N10, oballOutP54N11, oballOutP54N12, oballOutP54N13, oballOutP54N14,
    oballOutP54N15, oballOutP54N16, oballOutP54N17, oballOutP54N18, oballOutP54N19,
    oballOutP54N20, oballOutP54N21, oballOutP54N22, oballOutP54N23, oballOutP54N24,
    oballOutP54N25, oballOutP54N26, oballOutP54N27, oballOutP54N28, oballOutP54N29,
    oballOutP54N30, oballOutP54N31] i 0

/-- **Every node of panel `54` passed its six checks**: for `i < 32` the outputs of the node,
as a program of the node, are the stored literal, the flag of each of its five blocks is `1`,
the unscaled entry rows fit `56` bits, and the table rows of each group pass the group
check. -/
theorem oballPanelChecksP54 : ∀ i < 32, NodeChecks 54 i (oballPanelOutP54 i) := by
  intro i hi
  interval_cases i
  exacts [
    nodeChecks_of_five (s := nodeShift 54) rfl oballGroupP54N0G0 oballGroupP54N0G1 oballGroupP54N0G2
      oballGroupP54N0G3 oballGroupP54N0G4 oballOutputP54N0,
    nodeChecks_of_five (s := nodeShift 54) rfl oballGroupP54N1G0 oballGroupP54N1G1 oballGroupP54N1G2
      oballGroupP54N1G3 oballGroupP54N1G4 oballOutputP54N1,
    nodeChecks_of_five (s := nodeShift 54) rfl oballGroupP54N2G0 oballGroupP54N2G1 oballGroupP54N2G2
      oballGroupP54N2G3 oballGroupP54N2G4 oballOutputP54N2,
    nodeChecks_of_five (s := nodeShift 54) rfl oballGroupP54N3G0 oballGroupP54N3G1 oballGroupP54N3G2
      oballGroupP54N3G3 oballGroupP54N3G4 oballOutputP54N3,
    nodeChecks_of_five (s := nodeShift 54) rfl oballGroupP54N4G0 oballGroupP54N4G1 oballGroupP54N4G2
      oballGroupP54N4G3 oballGroupP54N4G4 oballOutputP54N4,
    nodeChecks_of_five (s := nodeShift 54) rfl oballGroupP54N5G0 oballGroupP54N5G1 oballGroupP54N5G2
      oballGroupP54N5G3 oballGroupP54N5G4 oballOutputP54N5,
    nodeChecks_of_five (s := nodeShift 54) rfl oballGroupP54N6G0 oballGroupP54N6G1 oballGroupP54N6G2
      oballGroupP54N6G3 oballGroupP54N6G4 oballOutputP54N6,
    nodeChecks_of_five (s := nodeShift 54) rfl oballGroupP54N7G0 oballGroupP54N7G1 oballGroupP54N7G2
      oballGroupP54N7G3 oballGroupP54N7G4 oballOutputP54N7,
    nodeChecks_of_five (s := nodeShift 54) rfl oballGroupP54N8G0 oballGroupP54N8G1 oballGroupP54N8G2
      oballGroupP54N8G3 oballGroupP54N8G4 oballOutputP54N8,
    nodeChecks_of_five (s := nodeShift 54) rfl oballGroupP54N9G0 oballGroupP54N9G1 oballGroupP54N9G2
      oballGroupP54N9G3 oballGroupP54N9G4 oballOutputP54N9,
    nodeChecks_of_five (s := nodeShift 54) rfl oballGroupP54N10G0 oballGroupP54N10G1
      oballGroupP54N10G2 oballGroupP54N10G3 oballGroupP54N10G4 oballOutputP54N10,
    nodeChecks_of_five (s := nodeShift 54) rfl oballGroupP54N11G0 oballGroupP54N11G1
      oballGroupP54N11G2 oballGroupP54N11G3 oballGroupP54N11G4 oballOutputP54N11,
    nodeChecks_of_five (s := nodeShift 54) rfl oballGroupP54N12G0 oballGroupP54N12G1
      oballGroupP54N12G2 oballGroupP54N12G3 oballGroupP54N12G4 oballOutputP54N12,
    nodeChecks_of_five (s := nodeShift 54) rfl oballGroupP54N13G0 oballGroupP54N13G1
      oballGroupP54N13G2 oballGroupP54N13G3 oballGroupP54N13G4 oballOutputP54N13,
    nodeChecks_of_five (s := nodeShift 54) rfl oballGroupP54N14G0 oballGroupP54N14G1
      oballGroupP54N14G2 oballGroupP54N14G3 oballGroupP54N14G4 oballOutputP54N14,
    nodeChecks_of_five (s := nodeShift 54) rfl oballGroupP54N15G0 oballGroupP54N15G1
      oballGroupP54N15G2 oballGroupP54N15G3 oballGroupP54N15G4 oballOutputP54N15,
    nodeChecks_of_five (s := nodeShift 54) rfl oballGroupP54N16G0 oballGroupP54N16G1
      oballGroupP54N16G2 oballGroupP54N16G3 oballGroupP54N16G4 oballOutputP54N16,
    nodeChecks_of_five (s := nodeShift 54) rfl oballGroupP54N17G0 oballGroupP54N17G1
      oballGroupP54N17G2 oballGroupP54N17G3 oballGroupP54N17G4 oballOutputP54N17,
    nodeChecks_of_five (s := nodeShift 54) rfl oballGroupP54N18G0 oballGroupP54N18G1
      oballGroupP54N18G2 oballGroupP54N18G3 oballGroupP54N18G4 oballOutputP54N18,
    nodeChecks_of_five (s := nodeShift 54) rfl oballGroupP54N19G0 oballGroupP54N19G1
      oballGroupP54N19G2 oballGroupP54N19G3 oballGroupP54N19G4 oballOutputP54N19,
    nodeChecks_of_five (s := nodeShift 54) rfl oballGroupP54N20G0 oballGroupP54N20G1
      oballGroupP54N20G2 oballGroupP54N20G3 oballGroupP54N20G4 oballOutputP54N20,
    nodeChecks_of_five (s := nodeShift 54) rfl oballGroupP54N21G0 oballGroupP54N21G1
      oballGroupP54N21G2 oballGroupP54N21G3 oballGroupP54N21G4 oballOutputP54N21,
    nodeChecks_of_five (s := nodeShift 54) rfl oballGroupP54N22G0 oballGroupP54N22G1
      oballGroupP54N22G2 oballGroupP54N22G3 oballGroupP54N22G4 oballOutputP54N22,
    nodeChecks_of_five (s := nodeShift 54) rfl oballGroupP54N23G0 oballGroupP54N23G1
      oballGroupP54N23G2 oballGroupP54N23G3 oballGroupP54N23G4 oballOutputP54N23,
    nodeChecks_of_five (s := nodeShift 54) rfl oballGroupP54N24G0 oballGroupP54N24G1
      oballGroupP54N24G2 oballGroupP54N24G3 oballGroupP54N24G4 oballOutputP54N24,
    nodeChecks_of_five (s := nodeShift 54) rfl oballGroupP54N25G0 oballGroupP54N25G1
      oballGroupP54N25G2 oballGroupP54N25G3 oballGroupP54N25G4 oballOutputP54N25,
    nodeChecks_of_five (s := nodeShift 54) rfl oballGroupP54N26G0 oballGroupP54N26G1
      oballGroupP54N26G2 oballGroupP54N26G3 oballGroupP54N26G4 oballOutputP54N26,
    nodeChecks_of_five (s := nodeShift 54) rfl oballGroupP54N27G0 oballGroupP54N27G1
      oballGroupP54N27G2 oballGroupP54N27G3 oballGroupP54N27G4 oballOutputP54N27,
    nodeChecks_of_five (s := nodeShift 54) rfl oballGroupP54N28G0 oballGroupP54N28G1
      oballGroupP54N28G2 oballGroupP54N28G3 oballGroupP54N28G4 oballOutputP54N28,
    nodeChecks_of_five (s := nodeShift 54) rfl oballGroupP54N29G0 oballGroupP54N29G1
      oballGroupP54N29G2 oballGroupP54N29G3 oballGroupP54N29G4 oballOutputP54N29,
    nodeChecks_of_five (s := nodeShift 54) rfl oballGroupP54N30G0 oballGroupP54N30G1
      oballGroupP54N30G2 oballGroupP54N30G3 oballGroupP54N30G4 oballOutputP54N30,
    nodeChecks_of_five (s := nodeShift 54) rfl oballGroupP54N31G0 oballGroupP54N31G1
      oballGroupP54N31G2 oballGroupP54N31G3 oballGroupP54N31G4 oballOutputP54N31]

/-- The weighted sum of the pair rows of the block `0` at the `32` nodes of panel `54`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP54G0 : ℕ := kernel_nat% (panelSumNat 54 0 oballPanelOutP54)

/-- The literal of the block `0` of panel `54` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP54G0 :
    (oballPanelSumP54G0 : ℤ) = panelSumInt 54 0 oballPanelOutP54 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `1` at the `32` nodes of panel `54`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP54G1 : ℕ := kernel_nat% (panelSumNat 54 1 oballPanelOutP54)

/-- The literal of the block `1` of panel `54` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP54G1 :
    (oballPanelSumP54G1 : ℤ) = panelSumInt 54 1 oballPanelOutP54 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `2` at the `32` nodes of panel `54`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP54G2 : ℕ := kernel_nat% (panelSumNat 54 2 oballPanelOutP54)

/-- The literal of the block `2` of panel `54` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP54G2 :
    (oballPanelSumP54G2 : ℤ) = panelSumInt 54 2 oballPanelOutP54 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `3` at the `32` nodes of panel `54`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP54G3 : ℕ := kernel_nat% (panelSumNat 54 3 oballPanelOutP54)

/-- The literal of the block `3` of panel `54` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP54G3 :
    (oballPanelSumP54G3 : ℤ) = panelSumInt 54 3 oballPanelOutP54 := by
  cega [fast]

/-- The weighted sum of the pair rows of the block `4` at the `32` nodes of panel `54`, plus
the bias of `930` slots of `256` bits, computed by the kernel's evaluator. -/
noncomputable def oballPanelSumP54G4 : ℕ := kernel_nat% (panelSumNat 54 4 oballPanelOutP54)

/-- The literal of the block `4` of panel `54` is the weighted sum of the pair rows of its
nodes plus the bias (`panelSumInt`), by a second kernel run. -/
theorem oballPanelSumEqP54G4 :
    (oballPanelSumP54G4 : ℤ) = panelSumInt 54 4 oballPanelOutP54 := by
  cega [fast]

/-- The stored sums of the five blocks of panel `54`, and `0` for `g ≥ 5`. -/
noncomputable def oballPanelSumsP54 (g : ℕ) : ℕ :=
  List.getD [
    oballPanelSumP54G0, oballPanelSumP54G1, oballPanelSumP54G2, oballPanelSumP54G3,
    oballPanelSumP54G4] g 0

/-- **The sums of the rule on panel `54`**: for `g < 5` the stored sum of the block `g` is the
sum `panelPairSum panelScale 64 930 (ballBlockOut g) 54` of the wide pair rows of the outputs
of the block at the `32` nodes with the scaled integer weights, plus `zBias 256 930`. -/
theorem oballPanelPairSumP54 : ∀ g < 5, (oballPanelSumsP54 g : ℤ) =
    panelPairSum panelScale 64 930 (ballBlockOut g) 54 + zBias 256 930 := by
  intro g hg
  rw [← panelSumInt_eq 54 g fun i hi ↦ (oballPanelChecksP54 i hi).out_eq]
  interval_cases g
  exacts [
    oballPanelSumEqP54G0, oballPanelSumEqP54G1, oballPanelSumEqP54G2,
    oballPanelSumEqP54G3, oballPanelSumEqP54G4]

end NavierStokes.Nonuniqueness.Exact.OddBall
