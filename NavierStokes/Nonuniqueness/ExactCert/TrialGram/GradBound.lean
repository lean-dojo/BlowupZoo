/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.GradSums
public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.GradColumnChecks
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.Bound
public import NavierStokes.Nonuniqueness.Exact.Trial.GradUpper
public import Upstream.SymLean.Numerics.LDLProposal
public import Upstream.SymLean.Numerics.SandwichProposal
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.ExactCert.TrialGram.GradSums
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.Total
public meta import NavierStokes.Nonuniqueness.Exact.Trial.GradUpper
public meta import Upstream.SymLean.Numerics.LDLProposal
public meta import Upstream.SymLean.Numerics.SandwichProposal

/-!
# The bound (4.80) of the November data

## Motivation

(4.80) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) is `Θ_∇φ^U ≤ 4.8`:
`‖∇(G^U f)‖ ≤ 4.8 ‖f‖` for every square integrable `f`. Do the node family of the fields
`Q ψ̄_j` and the gradient family of the fields `φ_j^U` give it?

## The idea

Remark 8 of the paper bounds the norm of `∇G^U` by matrices `U`, `V` above the Gram matrices of
the fields `q_j^U` and of the gradients `∇φ_j^U` with `U V U ⪯ 4.8² U`. Both matrices are
integers on the grid `2⁻⁴⁰`: `U` is read from the total of the node family, `V` from the 302
stored values of the gradient family, whose stored columns the kernel has tested. So
`10² (4.8² U - U V U)` has integer entries on the grid `2⁻¹²⁰`, and the kernel checks an `LDLᵀ`
factor of it that compiled code proposes during elaboration. The check has no rounding and no
shift. That `U` is onto is the check of `U` in the node family.

## Main results

All for one example, the November data.

* `trialGradSandwich_ldlt`: the dense check of `10² (4.8² U - U V U)`.
* `even_grad_amplification_le : EvenGradAmplificationLe`: the bound (4.80).

## Relations

`even_grad_amplification_le_of_families`, `trialGradVz` (`Exact/Trial/GradUpper.lean`);
`abs_integral_inner_qEven_sub_evenQGramQ_le`, `evenQUpper_ldlt`
(`ExactCert/EvenQGram/Bound.lean`); `trialGradSums`, `trialGradSums_check` (`GradSums.lean`);
`trialGradColumnsSound` (`GradColumnChecks.lean`); `sum_gradRowWeight`,
`trialGradRowWeightSum_le` (`GradWeightSums.lean`); `CAS.Numerics.sandwichProposal` (staged;
it reads the two matrices once into arrays, because an entry of `V` is a sum of 302 stored
numbers). The twin for (4.79) is `Bound.lean`.

## What stays open

Nothing for (4.80). (4.83) has the same test for the fields `F_j^U` and is `even_forcing_le`
(`ExactCert/ForcingGram/EvenForcingBound.lean`); (4.77) is `even_residual_le`
(`ExactCert/OperatorRows/EvenResidualBound.lean`).
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- A proposal of an `LDLᵀ` factor of `10² (4.8² U - U V U)` on the scale `2 ^ 120`, shifted by
`5`, computed during elaboration. -/
def trialGradSandwichFactor : ℕ :=
  computed_nat% (sandwichProposal 256 120 (evenQUpper evenQTotalLit) (trialGradVz trialGradSums)
    40 40 (48 ^ 2) (10 ^ 2) (2 ^ 120 / 20 * 10 ^ 2))

/-- **`U V U ⪯ 4.8² U`** for the upper matrices `U` of the Gram matrix of the fields `q_j^U` and
`V` of the gradient form of the fields `φ_j^U`: the dense check of the integer matrix
`10² (4.8² U - U V U)` passes with the proposed factor and the shift `0`. -/
theorem trialGradSandwich_ldlt : ldltCheck
    (sandwichResidual (evenQUpper evenQTotalLit) (trialGradVz trialGradSums) 40 40 (48 ^ 2)
      (10 ^ 2))
    (ldltFactor 256 trialGradSandwichFactor) (ldltDiagonal 256 trialGradSandwichFactor)
    (2 * 40 + 40) 0 = true := by
  cega

/-- **(4.80)**, p. 43 of arXiv:2509.25116v3: `Θ_∇φ^U ≤ 4.8`. For every square integrable `f`,
`‖∇(G^U f)‖_{L²} ≤ 4.8 ‖f‖_{L²}`, with the Frobenius norm of the matrix. It is the spectral
bound of Remark 8, tested as the authors' code tests it: upper matrices `U`, `V` of the Gram
matrices of the fields `q_j^U` and of the gradients `∇φ_j^U`, and the matrix inequality
`U V U ⪯ 4.8² U`, here as an exact check on integers. The matrix `V` comes from the exact rule
for the gradient energy of decaying fields, 302 kernel checks of its `β` rows and 33 kernel
tests of the stored angular Gram matrices. -/
theorem even_grad_amplification_le : EvenGradAmplificationLe :=
  even_grad_amplification_le_of_families
    (fun _ _ hab ↦ abs_integral_inner_qEven_sub_evenQGramQ_le hab) (by norm_num)
    trialGradColumnsSound (fun a h₁ h₂ ↦ trialGradSums_check a h₁ h₂)
    (sum_gradRowWeight.trans_le trialGradRowWeightSum_le) trialGradSandwich_ldlt evenQUpper_ldlt
    (by norm_num)

end NavierStokes.Nonuniqueness.Exact.November
