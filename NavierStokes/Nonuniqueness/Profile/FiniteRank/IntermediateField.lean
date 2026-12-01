/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorEnergy
public import NavierStokes.Nonuniqueness.Ball.Eigenfunctions
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.FrozenEvenFields

/-!
# The intermediate fields of the residual Gram certificate

`intermediateField j` is `(4π)^(-1/2)` times the field `tableField 22` of the intermediate tables of
the field `j` (`intermediateTables`, the tables of `intermediateCoeffs` read at the degrees of the
operator tables of the even fields). It is square integrable (`memLp_two_intermediateField`), and
its energy outside `B(0, 32)` is `22³` times the integral of the summed squared tables against
`sin θ` over `[β₁, π/2] × [0, π/2]` (`integral_compl_ball_intermediateField`). The operator energy
of the frozen field less the intermediate field is `(4π)⁻¹` times that of the stored field with the
paper's pressure (`paperEvenField`) less `tableField 22` of the negated tables
(`integral_fieldOperator_frozenEvenFields_sub_intermediateField`), a node sum by
`DecayingCoefficients.integral_sq_fieldOperator_sub_eq_nodes`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open MeasureTheory PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems.Spherical Real
open scoped ENNReal

/-- The intermediate tables of the field `j` at the degrees of the operator tables. -/
def intermediateTables (j : Fin 19) (k : Fin 3) : TrigPoly2 3006 601 ℝ :=
  (intermediateTable (intermediateCoeffs j) k).resize

/-- Every intermediate field table has the velocity parities at all four compactified boundaries. -/
theorem velocityParity_intermediateTables (j : Fin 19) :
    VelocityParity (intermediateTables j) :=
  velocityParity_intermediateTable (intermediateCoeffs j) (by norm_num) (by norm_num)

/-- The specialized intermediate tables evaluate to the generic table built from
`intermediateCoeffs`. -/
theorem eval_intermediateTables (j : Fin 19) (k : Fin 3) (β θ : ℝ) :
    (intermediateTables j k).eval β θ = (intermediateTable (intermediateCoeffs j) k).eval β θ :=
  eval_resize (by norm_num) (by norm_num) _ β θ

/-- The intermediate field of the field `j`. -/
def intermediateField (j : Fin 19) : ℝ^3 → ℝ^3 :=
  Ball.eigenvectorNormalization • tableField 22 (intermediateTables j)

/-- Each of the 19 intermediate fields is square integrable over ℝ³. -/
theorem memLp_two_intermediateField (j : Fin 19) : MemLp (intermediateField j) 2 volume :=
  (memLp_two_tableField (by norm_num) (velocityParity_intermediateTables j)).const_smul _

/-- **The energy of the intermediate field outside the ball.** -/
theorem integral_compl_ball_intermediateField (j : Fin 19) :
    ∫ x in (Metric.ball (0 : ℝ^3) 32)ᶜ, ‖intermediateField j x‖ ^ 2 =
      22 ^ 3 * ∫ β in ballAngle..(π / 2), ∫ θ in (0 : ℝ)..(π / 2),
        (∑ k, (intermediateTable (intermediateCoeffs j) k).eval β θ ^ 2) * sin θ := by
  set f := tableField 22 (intermediateTables j)
  have hp := velocityParity_intermediateTables j
  have hm : AEStronglyMeasurable f volume :=
    (memLp_two_tableField (s := 22) (by norm_num) hp).aestronglyMeasurable
  have hσ : Ball.eigenvectorNormalization ^ 2 = (4 * π)⁻¹ := Ball.eigenvectorNormalization_sq
  have e1 : ∀ x, ‖intermediateField j x‖ ^ 2 = Ball.eigenvectorNormalization ^ 2 * ‖f x‖ ^ 2 :=
    fun x ↦ by
      rw [intermediateField, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [e1]
  rw [integral_const_mul]
  have hI : 0 ≤ ∫ β in ballAngle..(π / 2), ∫ θ in (0 : ℝ)..(π / 2),
      (∑ k, (intermediateTable (intermediateCoeffs j) k).eval β θ ^ 2) * sin θ :=
    intervalIntegral.integral_nonneg ballAngle_lt.le fun β _ ↦
      intervalIntegral.integral_nonneg (by linarith [pi_pos]) fun θ hθ ↦
        mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, pi_pos]))
  have hl := setLIntegral_compl_ball_sq_compactifiedFrameField
    (T := fun k β θ ↦ (intermediateTables j k).eval β θ) (by norm_num : (0 : ℝ) < 22)
    (fun k ↦ (intermediateTables j k).continuous_eval) hp.axis hp.sum_sq_pi_sub
    (by norm_num : (0 : ℝ) < 32)
  rw [arctan_div_ballAngle] at hl
  simp only [eval_intermediateTables] at hl
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    (hm.norm.pow 2).restrict]
  change Ball.eigenvectorNormalization ^ 2 * (∫⁻ x in (Metric.ball (0 : ℝ^3) 32)ᶜ,
    ENNReal.ofReal (‖compactifiedFrameField 22 (fun k β θ ↦ (intermediateTables j k).eval β θ)
      x‖ ^ 2)).toReal = _
  simp only [eval_intermediateTables]
  rw [hl, ENNReal.toReal_ofReal (by positivity), hσ]
  field_simp

/-- The field operator is linear in the field. -/
theorem DecayingCoefficients.fieldOperator_smul {N₁ K₁ M L : ℕ}
    (A : SpectralProfile.CandidateCoefficients N₁ K₁) (B : DecayingCoefficients M L) (c : ℝ) :
    DecayingCoefficients.fieldOperator A (c • B) = c • DecayingCoefficients.fieldOperator A B := by
  funext x
  simp only [DecayingCoefficients.fieldOperator, DecayingCoefficients.cartesianVelocity_smul,
    DecayingCoefficients.cartesianPressure_smul, stationaryVelocityLinearization_const_smul,
    gradient_const_smul_field, Pi.smul_apply, smul_add]

/-- The field of the negated tables is the negated field. -/
theorem tableField_neg {Dβ Dθ : ℕ} (s : ℝ) (p : Fin 3 → TrigPoly2 Dβ Dθ ℝ) :
    tableField s (fun k ↦ -p k) = -tableField s p := by
  funext x
  simp only [tableField, compactifiedFrameField, axisymmetricField, compactifiedProfile,
    TrigPoly2.eval_neg, mul_neg, Pi.neg_apply]
  rw [← _root_.map_neg]
  rfl

/-- **The operator energy against the intermediate field** as `(4π)⁻¹` times that of the stored
field with the paper's pressure against the negated intermediate tables. -/
theorem integral_fieldOperator_frozenEvenFields_sub_intermediateField (j : Fin 19) :
    ∫ x, ‖DecayingCoefficients.fieldOperator frozenCandidate (frozenEvenFields j) x -
      intermediateField j x‖ ^ 2 =
      (4 * π)⁻¹ * ∫ x, ‖DecayingCoefficients.fieldOperator frozenCandidate (paperEvenField j) x -
        tableField 22 (fun k ↦ -intermediateTables j k) x‖ ^ 2 := by
  have hσ : Ball.eigenvectorNormalization ^ 2 = (4 * π)⁻¹ := Ball.eigenvectorNormalization_sq
  rw [← hσ, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [frozenEvenFields, DecayingCoefficients.fieldOperator_smul, intermediateField,
    tableField_neg, Pi.smul_apply, Pi.neg_apply, sub_neg_eq_add]
  set a := DecayingCoefficients.fieldOperator frozenCandidate (paperEvenField j) x
  set b := tableField 22 (intermediateTables j) x
  rw [show -Ball.eigenvectorNormalization • a - Ball.eigenvectorNormalization • b =
      (-Ball.eigenvectorNormalization) • (a + b) by
      rw [smul_add, neg_smul, neg_smul]; abel,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, neg_sq]

end NavierStokes.Nonuniqueness.FiniteRank
