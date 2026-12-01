/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.GradSums
public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.GradWeightSums
public import NavierStokes.Nonuniqueness.Exact.Trial.GradRowSums

/-!
# The summed row Gram matrix of the gradients of the November fields against its stored matrix

## Motivation

The gradient family of (4.80) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) has one kernel
check for each of the 302 `β` rows of the gradient rule (`GradRows00.lean` to `GradRows75.lean`,
collected in `GradSums.lean`). What do the 302 checks give together, for the 18 even inverse
fields of the November data?

## The idea

Each check is `rowPartialCheckOf 18 320` for the weighted row Gram matrix of the row. The
general statement `abs_gradRowSumOf_sub_le` adds the 302 errors.

## Main results

All for one example, the November data with the stored columns `trialGradCol`.

* `trialGradCheck_eq`: the check of a row in terms of the general programs.
* `abs_trialGradRowSum_sub_le`: every entry of the summed weighted row Gram matrix
  `gradRowSumOf trigTableLiteral606 trialGradRow trialGradCol` is within `302 · 2³²⁰` of `2³²⁰`
  times the entry of `storedGradOf 18 trialGradSums`.
* `sum_gradOmega_le`: the sum of the weights `gradOmega` of the 304 rows is at most
  `π / 606 · 1498449373`.

## Relations

`trialGradSums`, `trialGradSums_check` (`GradSums.lean`), `trialGradCheck`, `trialGradCol`
(`GradColumns.lean`), `trialGradRow`, `trialGradCheckOf` (`Exact/Trial/GradPrograms.lean`),
`gradRowSumOf`, `storedGradOf`, `abs_gradRowSumOf_sub_le`, `sum_gradOmega_mul_eq`
(`Exact/Trial/GradRowSums.lean`), `sum_gradRowWeight`, `trialGradRowWeightSum_le`
(`GradWeightSums.lean`). The
twin for the mass is the use of `abs_rowSumOf_sub_le` inside
`November.integral_norm_sq_sum_smul_phiEven_le` (`Exact/Trial/MassFinal.lean`). No module uses
the statements of this one: `even_grad_amplification_le` (`GradBound.lean`) passes the 302 checks
and the sum of the integer weights to `sum_integral_norm_sq_sum_smul_fderiv_phiEven_le`
(`Exact/Trial/GradFinal.lean`), which uses the general `gradRowSumOf_form_le`.

## What stays open

Nothing here. These are statements about integers and about the weights. The stored columns
`trialGradCol` are tested in `GradColumnChecks.lean`, and the bound of the gradient form of the
fields is in `Exact/Trial/GradFinal.lean`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.SpectralProfile (trigTableLiteral606)

/-- The check of the `β` row `a` is `rowPartialCheckOf 18 320` for the weighted row Gram matrix
of the row, with the rows `trialGradRow` and the stored columns `trialGradCol`. -/
theorem trialGradCheck_eq (a S : ℕ) :
    trialGradCheck a S = rowPartialCheckOf 18 320 (fun m ↦ signedSlot 128 m S)
      (gradPartialOf trigTableLiteral606 trialGradRow trialGradCol a) := rfl

/-- **The 302 row checks together.** Every entry of the summed weighted row Gram matrix of the
gradients of the 18 even inverse fields is within `302 · 2³²⁰` of `2³²⁰` times the entry of the
summed stored matrix. -/
theorem abs_trialGradRowSum_sub_le {i j : ℕ} (hi : i < 18) (hj : j < 18) :
    |gradRowSumOf trigTableLiteral606 trialGradRow trialGradCol i j -
        2 ^ 320 * storedGradOf 18 trialGradSums i j| ≤ 302 * 2 ^ 320 := by
  refine abs_gradRowSumOf_sub_le (fun a h₁ h₂ ↦ ?_) hi hj
  rw [← trialGradCheck_eq]
  exact trialGradSums_check a h₁ h₂

/-- **The sum of the row weights of the gradient rule** is at most `π / 606 · 1498449373`
(about `7.77 · 10⁶`): the sum of the integer weights is kernel-checked. -/
theorem sum_gradOmega_le :
    ∑ a : Fin 304, gradOmega trigTableLiteral606 a ≤ Real.pi / 606 * 1498449373 := by
  have h := sum_gradOmega_mul_eq trigTableLiteral606 (fun _ ↦ 1)
  simp only [mul_one] at h
  rw [h, ← Nat.cast_sum, sum_gradRowWeight]
  have hle : (trialGradRowWeightSum : ℝ) ≤ 1498449373 * 2 ^ 128 := by
    exact_mod_cast trialGradRowWeightSum_le
  have hπ := Real.pi_pos
  calc Real.pi / (606 * 2 ^ 128) * (trialGradRowWeightSum : ℝ)
      ≤ Real.pi / (606 * 2 ^ 128) * (1498449373 * 2 ^ 128) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = Real.pi / 606 * 1498449373 := by
        field_simp

end NavierStokes.Nonuniqueness.Exact.November
