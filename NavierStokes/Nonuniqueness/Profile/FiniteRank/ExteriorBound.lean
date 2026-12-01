/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorValues
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorChecks
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateField

/-!
# The energy of the intermediate fields outside the ball

`∫_{|x| ≥ 32} ‖intermediateField j‖² ≤ exteriorBound j`
(`integral_compl_ball_intermediateField_le`), with
`exteriorBound j = 22³ ∑ₖ (v_{jk} + 2^59 S_{jk}²) / 2^174` from the program values `v_{jk}` and the
absolute coefficient sums `S_{jk}` (`ExteriorValues`), and `∑ⱼ exteriorBound j ≤ 2.25 · 10^-9`
(`sum_exteriorBound_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open MeasureTheory Real

/-- The bound of the exterior energy of the intermediate field `j`. -/
def exteriorBound (j : Fin 19) : ℝ :=
  22 ^ 3 * ∑ k, ((extValueTable j k : ℝ) + 2 ^ 59 * (coeffAbsSumTable j k : ℝ) ^ 2) / 2 ^ 174

/-- The coefficient-sum table equals the sum of absolute coefficients of each of the 19 intermediate
fields and its three components. -/
theorem coeffAbsSum_eq_table (j : Fin 19) (k : Fin 3) :
    coeffAbsSum j k = coeffAbsSumTable j k := by
  rw [← coeffAbsSumNat_eq_table, coeffAbsSumNat_eq, coeffAbsSum]
  rfl

/-- **The energy outside the ball** of the intermediate field of the field `j`. -/
theorem integral_compl_ball_intermediateField_le (j : Fin 19) :
    ∫ x in (Metric.ball (0 : ℝ^3) 32)ᶜ, ‖intermediateField j x‖ ^ 2 ≤ exteriorBound j := by
  rw [integral_compl_ball_intermediateField, exteriorBound]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h := integral_integral_exterior_le exteriorLiterals exteriorLiterals_check
    (fun n hn ↦ abs_jHat_sub_le hn) (fun e he ↦ abs_muHat_sub_le he) j
  simpa only [extValue_eq_table, coeffAbsSum_eq_table] using h

/-- The sum of all 19 certified exterior mass bounds is at most `9/4 * 10^-9`. -/
theorem sum_exteriorBound_le : ∑ j, exteriorBound j ≤ 9 / 4 * 10 ^ (-9 : ℤ) := by
  simp only [exteriorBound, Fin.sum_univ_succ, Fin.sum_univ_zero, extValueTable,
    coeffAbsSumTable]
  norm_num

end NavierStokes.Nonuniqueness.FiniteRank
