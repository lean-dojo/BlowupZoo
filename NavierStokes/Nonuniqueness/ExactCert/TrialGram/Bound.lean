/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.MassSums
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.Bound
public import NavierStokes.Nonuniqueness.Exact.Trial.MassUpper
public import Upstream.SymLean.Numerics.LDLProposal
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.ExactCert.TrialGram.MassSums
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.Total
public meta import NavierStokes.Nonuniqueness.Exact.Trial.MassUpper
public meta import Upstream.SymLean.Numerics.LDLProposal

/-!
# The bound (4.79) of the November data

## Motivation

(4.79) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) is `Θ_φ^U ≤ 4.29`:
`‖G^U f‖ ≤ 4.29 ‖f‖` for every square integrable `f`. Do the node family of the fields
`Q ψ̄_j` and the mass family of the fields `φ_j^U` give it?

## The idea

Remark 8 of the paper bounds the norm of `G^U` by matrices `U`, `V` above the Gram matrices of
the fields `q_j^U` and `φ_j^U` with `U V U ⪯ 4.29² U`. Both matrices are integers on the grid
`2⁻⁴⁰`: `U` is read from the total of the node family, `V` from the 76 stored sums of the mass
family. So `10⁴ (4.29² U - U V U)` has integer entries on the grid `2⁻¹²⁰`, and the kernel
checks an `LDLᵀ` factor of it that compiled code proposes during elaboration. The check has no
rounding and no shift. That `U` is onto is the check of `U` in the node family.

## Main results

All for one example, the November data.

* `trialSandwich_ldlt`: the dense check of `10⁴ (4.29² U - U V U)`.
* `even_amplification_le : EvenAmplificationLe`: the bound (4.79).

## Relations

`even_amplification_le_of_families`, `trialMassVz`, `trialSandwichN` (`Exact/Trial/MassUpper.lean`);
`abs_integral_inner_qEven_sub_evenQGramQ_le`, `evenQUpper_ldlt`
(`ExactCert/EvenQGram/Bound.lean`); `trialMassSums`, `trialMassRows_check` (`MassSums.lean`);
`CAS.Numerics.ldltProposal` (staged). `MassFinal.lean` of this folder has the upper matrix
`κ₁ G + κ₂ I` of the mass form.

## What stays open

Nothing for (4.79). (4.80) is `even_grad_amplification_le` (`GradBound.lean`), the twin of this
module for the gradients `∇φ_j^U`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- A proposal of an `LDLᵀ` factor of `10⁴ (4.29² U - U V U)` on the scale `2 ^ 120`, shifted by
`500`, computed during elaboration. -/
def trialSandwichFactor : ℕ :=
  computed_nat% (ldltProposal 256 18 120 (trialSandwichN evenQTotalLit trialMassSums)
    (2 ^ 120 / 20 * 100 ^ 2))

/-- **`U V U ⪯ 4.29² U`** for the upper matrices `U` of the Gram matrix of the fields `q_j^U` and
`V` of the mass form of the fields `φ_j^U`: the dense check of the integer matrix
`10⁴ (4.29² U - U V U)` passes with the proposed factor and the shift `0`. -/
theorem trialSandwich_ldlt : ldltCheck
    (sandwichResidual (evenQUpper evenQTotalLit) (trialMassVz trialMassSums) 40 40 (429 ^ 2)
      (100 ^ 2))
    (ldltFactor 256 trialSandwichFactor) (ldltDiagonal 256 trialSandwichFactor) (2 * 40 + 40) 0 =
      true := by
  cega

/-- **(4.79)**, p. 43 of arXiv:2509.25116v3: `Θ_φ^U ≤ 4.29`. For every square integrable `f`,
`‖G^U f‖_{L²} ≤ 4.29 ‖f‖_{L²}`. It is the spectral bound of Remark 8, tested as the authors'
code tests it: upper matrices `U`, `V` of the Gram matrices of the fields `q_j^U` and `φ_j^U`,
and the matrix inequality `U V U ⪯ 4.29² U`, here as an exact check on integers. -/
theorem even_amplification_le : EvenAmplificationLe :=
  even_amplification_le_of_families (fun _ _ hab ↦ abs_integral_inner_qEven_sub_evenQGramQ_le hab)
    (by norm_num) trialMassRows_check trialSandwich_ldlt evenQUpper_ldlt (by norm_num)

end NavierStokes.Nonuniqueness.Exact.November
