/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Correction.FiniteRankReductions
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorBound
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.FrozenEvenFields

/-!
# The residual Gram field through the intermediate fields

With `P_j = intermediateField j`, the residual Gram field of the frozen even fields follows from
bounds `T₁ j` of the operator energies `∫ ‖L_Ū F_j + ∇π_j - P_j‖²`, bounds `T₂ j` of the ball
energies `∫_{B(0,32)} ‖Q ψ̄_j - P_j‖²` and one weight `t > 0` with
`(1 + t) ∑ T₁ + (1 + 1/t) (∑ T₂ + 2.25 · 10^-9) ≤ residualGramBound`
(`even_residual_gram_of_intermediate`): the energies of the `P_j` outside the ball are certified
(`sum_exteriorBound_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness

open MeasureTheory Metric NavierStokes.Nonuniqueness.FiniteRank

/-- **The residual Gram field of the frozen even fields from the intermediate fields.** -/
theorem even_residual_gram_of_intermediate {T₁ T₂ : Fin 19 → ℝ} {t : ℝ} (ht : 0 < t)
    (h₁ : ∀ j, ∫ x, ‖DecayingCoefficients.fieldOperator frozenCandidate (frozenEvenFields j) x -
      intermediateField j x‖ ^ 2 ≤ T₁ j)
    (h₂ : ∀ j, ∫ x in ball (0 : ℝ^3) 32,
      ‖evenCompensatedEigenfunction j x - intermediateField j x‖ ^ 2 ≤ T₂ j)
    (hsum : (1 + t) * ∑ j, T₁ j + (1 + 1 / t) * (∑ j, T₂ j + 9 / 4 * 10 ^ (-9 : ℤ)) ≤
      (residualGramBound : ℝ)) (c : Fin 19 → ℝ) :
    ∫ x, ‖∑ j, c j • evenFieldResidual frozenEvenFields j x‖ ^ 2 ≤
      (residualGramBound : ℝ) * ∑ j, c j ^ 2 := by
  have hT₂ : ∀ j, ∫ x, ‖evenCompensatedEigenfunction j x - intermediateField j x‖ ^ 2 ≤
      T₂ j + exteriorBound j := fun j ↦ by
    rw [integral_norm_sq_sub_eq_ball_add (memLp_evenCompensatedEigenfunction j 2)
      (memLp_two_intermediateField j) fun x hx ↦ evenCompensatedEigenfunction_eq_zero_of_le j hx]
    exact add_le_add (h₂ j) (integral_compl_ball_intermediateField_le j)
  refine even_residual_gram_of_split frozenEvenFields frozenEvenFields_scale_pos intermediateField
    memLp_two_intermediateField (t := fun _ ↦ t) (fun _ ↦ ht) h₁ hT₂ ?_ c
  have h3 := sum_exteriorBound_le
  have ht' : 0 ≤ 1 + 1 / t := by positivity
  calc ∑ j, ((1 + t) * T₁ j + (1 + 1 / t) * (T₂ j + exteriorBound j))
      = (1 + t) * ∑ j, T₁ j + (1 + 1 / t) * (∑ j, T₂ j + ∑ j, exteriorBound j) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (1 + t) * ∑ j, T₁ j + (1 + 1 / t) * (∑ j, T₂ j + 9 / 4 * 10 ^ (-9 : ℤ)) := by
        gcongr
    _ ≤ _ := hsum

end NavierStokes.Nonuniqueness
