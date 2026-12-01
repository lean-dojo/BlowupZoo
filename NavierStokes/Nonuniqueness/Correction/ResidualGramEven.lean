/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Correction.ResidualGramIntermediate
public import NavierStokes.Nonuniqueness.EvenResidual.GramFinal

/-!
# The residual Gram field of the frozen even fields from the ball energies

The operator energies of the frozen even fields less the intermediate fields are certified
(`integral_frozenEvenFields_sub_intermediateField_le`, `T₁ j = evT1 j`, `∑ T₁ ≤ 2.68 · 10⁻⁷`), so
the residual Gram field follows from bounds `T₂ j` of the ball energies
`∫_{B(0,32)} ‖Q ψ̄_j - P_j‖²` with `∑ T₂ ≤ 10⁻⁶` (**`even_residual_gram_of_ball`**, with the
weight `t = 1`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness

open MeasureTheory Metric NavierStokes.Nonuniqueness.FiniteRank
  NavierStokes.Nonuniqueness.EvenResidual

/-- **The residual Gram field of the frozen even fields from bounds of the ball energies.** -/
theorem even_residual_gram_of_ball {T₂ : Fin 19 → ℝ}
    (h₂ : ∀ j, ∫ x in ball (0 : ℝ^3) 32,
      ‖evenCompensatedEigenfunction j x - intermediateField j x‖ ^ 2 ≤ T₂ j)
    (hT₂ : ∑ j, T₂ j ≤ 1 / 10 ^ 6) (c : Fin 19 → ℝ) :
    ∫ x, ‖∑ j, c j • evenFieldResidual frozenEvenFields j x‖ ^ 2 ≤
      (residualGramBound : ℝ) * ∑ j, c j ^ 2 := by
  refine even_residual_gram_of_intermediate (T₁ := fun j ↦ (evT1 j : ℝ)) (t := 1) one_pos
    integral_frozenEvenFields_sub_intermediateField_le h₂ ?_ c
  have h1 := sum_evT1_le
  have hB : (residualGramBound : ℝ) = 25 / 8687500 := by
    unfold residualGramBound Frozen.k7 Frozen.gram
    push_cast
    norm_num
  rw [hB]
  have e : (9 / 4 * 10 ^ (-9 : ℤ) : ℝ) = 9 / 4 / 10 ^ 9 := by norm_num
  rw [e]
  norm_num
  linarith

end NavierStokes.Nonuniqueness
