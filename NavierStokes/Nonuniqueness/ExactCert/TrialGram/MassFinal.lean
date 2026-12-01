/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Trial.MassFinal
public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.MassSums

/-!
# The upper matrix of the mass form of the even inverse fields of the November data

## Motivation

(4.79) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) needs, through Remark
8 (p. 33), a matrix above the Gram matrix of the 18 even inverse fields `φ_j` over `ℝ³`. Which
matrix do the 76 checks of the mass rows give?

## The idea

The theorem for any stored values that pass the 76 checks is applied to the stored values of
the batches.

## Main results

* `integral_norm_sq_sum_smul_phiEven_le_trialMassUpper` (one example, the November data, all
  coefficients `c`): `∫ |∑ₖ cₖ φₖ|² ≤ cᵀ V c` for `V = trialMassUpper trialMassSums`.

## Relations

`integral_norm_sq_sum_smul_phiEven_le` and `trialMassUpper` are those of
`Exact/Trial/MassFinal.lean`; the stored values and their checks are `trialMassSums` and
`trialMassRows_check` of `MassSums.lean`. The statement is the hypothesis `hV` of
`November.even_amplification_le_of_upper` (`Exact/Candidates/FiniteRankBounds.lean`).

## What stays open

Nothing for the mass form. For (4.79) the matrix above the Gram matrix of the fields `q_j` is
`evenQUpper` (`Exact/Forcing/EvenQBound.lean`). The certificate `hcert` of
`November.even_amplification_le_of_upper` is not stated for the matrix of this module: `Bound.lean`
states the dense check for the integer matrix `trialMassVz trialMassSums` above it
(`Exact/Trial/MassUpper.lean`).
Written by `Computation/Exact/generate-trial-mass.py`; do not edit.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.November

open MeasureTheory
open scoped Matrix

/-- **The matrix `trialMassUpper trialMassSums` is above the Gram matrix of the even inverse
fields `φ_j`** in the order of quadratic forms: `∫ |∑ₖ cₖ φₖ|² ≤ cᵀ V c` for every `c`. This is
the hypothesis `hV` of `even_amplification_le_of_upper`. The proof is
`integral_norm_sq_sum_smul_phiEven_le` with the 76 checks of the mass rows. -/
theorem integral_norm_sq_sum_smul_phiEven_le_trialMassUpper (c : Fin 18 → ℝ) :
    ∫ y, ‖∑ k, c k • phiEven k y‖ ^ 2 ≤ c ⬝ᵥ trialMassUpper trialMassSums *ᵥ c :=
  integral_norm_sq_sum_smul_phiEven_le trialMassSums trialMassRows_check c

end NavierStokes.Nonuniqueness.Exact.November
